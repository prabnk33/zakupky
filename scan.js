/* Scanner shared by all the apps (BP Money, Expenses, Partners, Закупки). The same file goes into every app.
   On its own thread (Web Worker) it finds pages and cleans them up, so the camera screen never freezes.
   Loaded in the page it is window.Scan: live camera, page queue, PDF. Nothing is sent anywhere. */
'use strict';
(function (root) {
const SCAN_VERSION = 1;
const IN_WORKER = typeof importScripts === 'function';
const MAX_OUT = 2200;                         // longest side of a finished page (px), about 200 dpi on Letter
const FILTER = {bw:[170,212], gray:[105,226], color:[115,236], ink:1}; // contrast settings: [dark point, white point]
const LENS = 0.78;                            // typical phone lens (focal length / long side of the picture)
const SHAPES = [11/8.5, 297/210, 85.6/53.98, 14/8.5];   // Letter, A4, ID card, Legal
let cv = null;

/* ---------- small helpers ---------- */
const dist = (a, b) => Math.hypot(a[0]-b[0], a[1]-b[1]);
function center(q) { return [(q[0][0]+q[1][0]+q[2][0]+q[3][0])/4, (q[0][1]+q[1][1]+q[2][1]+q[3][1])/4]; }
// corners clockwise, starting at the top left (works for pages lying at any angle)
function orderQuad(p) {
  const c = center(p), a = p.slice().sort((u, v) => Math.atan2(u[1]-c[1], u[0]-c[0]) - Math.atan2(v[1]-c[1], v[0]-c[0]));
  let k = 0, best = 1e9;
  a.forEach((q, i) => { const s = q[0]+q[1]; if (s < best) { best = s; k = i; } });
  return [a[k], a[(k+1)%4], a[(k+2)%4], a[(k+3)%4]];
}
function polyArea(q) { let s = 0; for (let i = 0; i < 4; i++) { const a = q[i], b = q[(i+1)%4]; s += a[0]*b[1]-b[0]*a[1]; } return Math.abs(s)/2; }
function convex(q) {
  let sg = 0;
  for (let i = 0; i < 4; i++) {
    const a = q[i], b = q[(i+1)%4], c = q[(i+2)%4], z = (b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0]);
    if (Math.abs(z) < 1e-6) return false;
    if (!sg) sg = Math.sign(z); else if (Math.sign(z) !== sg) return false;
  }
  return true;
}
// true when an outline is just the edge of the picture itself (not a document)
function frameLike(q, W, H) {
  const m = 0.025; let n = 0;
  for (const p of q) { const nx = p[0] < W*m || p[0] > W*(1-m), ny = p[1] < H*m || p[1] > H*(1-m); if (nx && ny) n++; }
  return n >= 3;
}

/* ---------- finding the page ---------- */
function toGray(rgba, w, h) {
  const src = cv.matFromImageData({data: rgba, width: w, height: h}), g = new cv.Mat();
  cv.cvtColor(src, g, cv.COLOR_RGBA2GRAY); src.delete(); return g;
}
// how well the four sides of an outline sit on real edges of something lighter than its surroundings
function sideScore(G, W, H, q) {
  const c = center(q), at = (x, y) => G[(y|0)*W+(x|0)], sides = [], P = Math.max(3, Math.max(W, H)*0.011);
  for (let i = 0; i < 4; i++) {
    const a = q[i], b = q[(i+1)%4], L = dist(a, b); if (L < 8) return null;
    let nx = (b[1]-a[1])/L, ny = -(b[0]-a[0])/L; if (nx*(c[0]-a[0])+ny*(c[1]-a[1]) > 0) { nx = -nx; ny = -ny; }   // pointing out
    let hit = 0, n = 0, sum = 0;
    for (let k = 1; k < 24; k++) {
      const t = k/24, x = a[0]+(b[0]-a[0])*t, y = a[1]+(b[1]-a[1])*t, ox = x+nx*P, oy = y+ny*P, ix = x-nx*P, iy = y-ny*P;
      if (ox < 0 || oy < 0 || ox >= W || oy >= H || ix < 0 || iy < 0 || ix >= W || iy >= H) continue;
      const d = at(ix, iy)-at(ox, oy); n++; sum += d; if (d > 5) hit++;
    }
    sides.push(n < 8 ? null : {hit: hit/n, diff: sum/n});    // null = this side runs along the edge of the picture
  }
  return sides;
}
function paperCheck(rgba, G, W, H, q, sides) {
  const [tl, tr, br, bl] = q, v = [], px = [];
  for (let b = 0.08; b <= 0.93; b += 0.05) for (let a = 0.08; a <= 0.93; a += 0.05) {
    const x = (1-b)*((1-a)*tl[0]+a*tr[0])+b*((1-a)*bl[0]+a*br[0]), y = (1-b)*((1-a)*tl[1]+a*tr[1])+b*((1-a)*bl[1]+a*br[1]);
    if (x >= 0 && y >= 0 && x < W && y < H) { const i = (y|0)*W+(x|0); v.push(G[i]); px.push(i); }
  }
  if (v.length < 60) return false;
  const s = v.slice().sort((a, b) => a-b), hi = s[(s.length*0.7)|0];          // brightness of the paper itself, ignoring ink
  if (hi < 45) return false;
  let sat = 0, n = 0;
  px.forEach((i, k) => { if (v[k] >= hi*0.92) { const o = i*4, mx = Math.max(rgba[o], rgba[o+1], rgba[o+2]), mn = Math.min(rgba[o], rgba[o+1], rgba[o+2]); sat += mx ? (mx-mn)/mx : 0; n++; } });
  if (sat/n > 0.34) return false;                                              // wood or colored things, not paper
  const seen = sides.filter(Boolean);
  if (seen.length < 2) return false;
  const paperShare = v.filter(x => x > hi*0.8).length/v.length;                // most of a page is bare paper
  return paperShare > 0.45 && seen.every(x => x.hit >= 0.62 && x.diff > 6);
}
function candidates(bin, W, H, out, pad) {
  const cs = new cv.MatVector(), hi = new cv.Mat(), area = W*H;
  cv.findContours(bin, cs, hi, cv.RETR_LIST, cv.CHAIN_APPROX_SIMPLE);
  const keep = [];
  for (let i = 0; i < cs.size(); i++) { const c = cs.get(i), r = cv.boundingRect(c); if (r.width*r.height > area*0.03) keep.push([i, r.width*r.height]); c.delete(); }
  keep.sort((a, b) => b[1]-a[1]);
  for (const [i] of keep.slice(0, 14)) {
    const c = cs.get(i), hull = new cv.Mat(); cv.convexHull(c, hull, false, true);
    for (const shape of [c, hull]) {
      const per = cv.arcLength(shape, true);
      for (const e of [0.02, 0.035, 0.055, 0.08]) {
        const ap = new cv.Mat(); cv.approxPolyDP(shape, ap, e*per, true);
        if (ap.rows === 4) {
          const q = []; for (let k = 0; k < 4; k++) q.push([ap.data32S[k*2]-pad, ap.data32S[k*2+1]-pad]);
          ap.delete();
          const o = orderQuad(q), A = polyArea(o);
          if (A > area*0.025 && A < area*0.99 && convex(o) && !frameLike(o, W, H) && !out.some(z => Math.max(...z.map((p, m) => dist(p, o[m]))) < 3)) out.push(o);
          break;
        }
        ap.delete();
      }
    }
    c.delete(); hull.delete();
  }
  cs.delete(); hi.delete();
}
// move every side onto the exact paper edge and rebuild the corners where the sides cross
function refine(G, W, H, q, reach) {
  const c = center(q), lines = []; let bent = 0;
  const at = (x, y) => { const X = Math.min(W-1.001, Math.max(0, x)), Y = Math.min(H-1.001, Math.max(0, y)), i = X|0, j = Y|0, u = X-i, v = Y-j, o = j*W+i; return (G[o]*(1-u)+G[o+1]*u)*(1-v)+(G[o+W]*(1-u)+G[o+W+1]*u)*v; };
  for (let i = 0; i < 4; i++) {
    const a = q[i], b = q[(i+1)%4], L = dist(a, b); let nx = (b[1]-a[1])/L, ny = -(b[0]-a[0])/L; if (nx*(c[0]-a[0])+ny*(c[1]-a[1]) > 0) { nx = -nx; ny = -ny; }
    const pts = [], R = Math.max(2, reach);
    for (let k = 0; k < 44; k++) {
      const t = 0.05+0.9*k/43, x = a[0]+(b[0]-a[0])*t, y = a[1]+(b[1]-a[1])*t;
      if (x+nx*R < 1 || y+ny*R < 1 || x+nx*R > W-2 || y+ny*R > H-2) continue;
      let best = 0, bd = null;
      for (let d = -R; d <= R; d += 0.5) { const g = at(x+nx*(d-1.5), y+ny*(d-1.5))-at(x+nx*(d+1.5), y+ny*(d+1.5)), s = g*(1-0.35*Math.abs(d)/R); if (s > best) { best = s; bd = d; } }
      if (bd !== null && best > 4) pts.push([t, bd]);
    }
    let line = null;
    if (pts.length >= 14) {                                 // the line most of the points agree on
      let bi = -1, bl = null; const tol = Math.max(0.9, R*0.12);
      for (let u = 0; u < pts.length; u += 2) for (let v = u+8; v < pts.length; v += 3) {
        const m = (pts[v][1]-pts[u][1])/(pts[v][0]-pts[u][0]), n = pts[u][1]-m*pts[u][0]; let s = 0;
        for (const p of pts) if (Math.abs(p[1]-m*p[0]-n) < tol) s++;
        if (s > bi) { bi = s; bl = [m, n]; }
      }
      if (bi >= pts.length*0.45 && bi >= 12) {
        const In = pts.filter(p => Math.abs(p[1]-bl[0]*p[0]-bl[1]) < tol); let st = 0, sd = 0, tt = 0, td = 0;
        In.forEach(p => { st += p[0]; sd += p[1]; tt += p[0]*p[0]; td += p[0]*p[1]; });
        const N = In.length, den = N*tt-st*st, m = den > 1e-6 ? (N*td-st*sd)/den : 0; line = [m, (sd-m*st)/N];
      }
    }
    if (!line && pts.length >= 14) bent++;                    // an edge is there but it isn't straight: not paper
    const [m, n] = line || [0, 0];
    lines.push([[a[0]+nx*n, a[1]+ny*n], [b[0]+nx*(m+n), b[1]+ny*(m+n)]]);
  }
  const X = (l1, l2) => {
    const [p, r] = l1, [s, t] = l2, d = (p[0]-r[0])*(s[1]-t[1])-(p[1]-r[1])*(s[0]-t[0]); if (Math.abs(d) < 1e-6) return null;
    const u = p[0]*r[1]-p[1]*r[0], v = s[0]*t[1]-s[1]*t[0]; return [(u*(s[0]-t[0])-(p[0]-r[0])*v)/d, (u*(s[1]-t[1])-(p[1]-r[1])*v)/d];
  };
  const o = [X(lines[3], lines[0]), X(lines[0], lines[1]), X(lines[1], lines[2]), X(lines[2], lines[3])];
  const lim = reach*3+2;
  const res = o.some((p, i) => !p || dist(p, q[i]) > lim) || !convex(o) ? q.slice() : o; res.bent = bent; return res;
}
// returns the page corners in picture pixels, or null. live=true also insists that it really looks like paper
function findPage(rgba, w, h, live) {
  const pad = 3, mats = [], M = m => (mats.push(m), m), list = [];
  let best = null;
  try {
    const gray = M(toGray(rgba, w, h)), bl = M(new cv.Mat()), pd = M(new cv.Mat());
    cv.GaussianBlur(gray, bl, new cv.Size(5, 5), 0);
    cv.copyMakeBorder(bl, pd, pad, pad, pad, pad, cv.BORDER_CONSTANT, new cv.Scalar(0));   // lets a page that touches the picture edge close up
    const G = bl.data, k3 = M(cv.getStructuringElement(cv.MORPH_RECT, new cv.Size(3, 3)));
    const judge = () => {
      for (const q of list) {
        if (q.done) continue; q.done = true;
        let r = refine(G, w, h, q, Math.max(w, h)*0.03); r = refine(G, w, h, r, Math.max(w, h)*0.012);
        const s = sideScore(G, w, h, r); if (!s) continue;
        const seen = s.filter(Boolean), sup = seen.reduce((a, x) => a+x.hit, 0)/Math.max(1, seen.length), worst = Math.min(1, ...seen.map(x => x.hit));
        const A = dist(r[0], r[1])+dist(r[2], r[3]), B = dist(r[1], r[2])+dist(r[3], r[0]);
        if (Math.max(A, B)/Math.min(A, B) > 6) continue;                       // slivers are table patterns
        if (live && (r.bent || !paperCheck(rgba, G, w, h, r, s))) continue;
        const score = Math.sqrt(polyArea(r)/(w*h))*(0.25+0.45*sup+0.3*worst)*(seen.length >= 3 ? 1 : 0.8);
        if (!best || score > best.score) best = {q: r, score, sup, worst};
      }
    };
    const passes = [
      () => { const e = M(new cv.Mat()); cv.Canny(pd, e, 30, 100); cv.dilate(e, e, k3); return e; },
      () => { const e = M(new cv.Mat()); cv.Canny(pd, e, 9, 32); cv.dilate(e, e, k3); return e; },          // pale edges: white desk, dim room
      () => { const t = M(new cv.Mat()), k9 = M(cv.getStructuringElement(cv.MORPH_RECT, new cv.Size(9, 9))); cv.threshold(pd, t, 0, 255, cv.THRESH_BINARY+cv.THRESH_OTSU); cv.morphologyEx(t, t, cv.MORPH_CLOSE, k9); return t; },
      () => { const t = M(new cv.Mat()), k9 = M(cv.getStructuringElement(cv.MORPH_RECT, new cv.Size(7, 7))); cv.adaptiveThreshold(pd, t, 255, cv.ADAPTIVE_THRESH_MEAN_C, cv.THRESH_BINARY, (Math.max(w, h)*0.3|0)|1, -4); cv.morphologyEx(t, t, cv.MORPH_CLOSE, k9); return t; }
    ];
    for (const p of passes) { candidates(p(), w, h, list, pad); judge(); if (best && best.worst > 0.85) break; }
  } finally { mats.forEach(m => { try { m.delete(); } catch (e) {} }); }
  if (!best || (!live && best.sup < 0.35)) return null;
  return best.q;
}
// small "fingerprint" of the page, to tell a new page from the one just taken
function fingerprint(rgba, w, h, q) {
  const g = toGray(rgba, w, h), o = new cv.Mat(), FW = 36, FH = 48;
  const A = cv.matFromArray(4, 1, cv.CV_32FC2, q.flat()), B = cv.matFromArray(4, 1, cv.CV_32FC2, [0,0, FW*2,0, FW*2,FH*2, 0,FH*2]), Mx = cv.getPerspectiveTransform(A, B), s = new cv.Mat();
  cv.warpPerspective(g, o, Mx, new cv.Size(FW*2, FH*2), cv.INTER_LINEAR, cv.BORDER_REPLICATE, new cv.Scalar());
  cv.resize(o, s, new cv.Size(FW, FH), 0, 0, cv.INTER_AREA);
  const bg = new cv.Mat(); cv.GaussianBlur(s, bg, new cv.Size(0, 0), 7);
  const f = new Float32Array(FW*FH); let e = 0;
  for (let y = 0; y < FH; y++) for (let x = 0; x < FW; x++) { const i = y*FW+x; if (x > 1 && y > 1 && x < FW-2 && y < FH-2) { f[i] = s.data[i]-bg.data[i]; e += f[i]*f[i]; } }
  [g, o, A, B, Mx, s, bg].forEach(m => m.delete());
  e = Math.sqrt(e/(FW*FH)); return {f, e, w: FW, h: FH};      // e = how much is printed on it (near 0 = blank)
}

// anything printed inside the outline? % of points clearly darker than the paper (a blank sheet is ~0)
function inkSeen(rgba, w, h, q) {
  const [tl, tr, br, bl] = q, v = [], at = (x, y) => { const i = ((Math.min(h-1, Math.max(0, y|0)))*w+Math.min(w-1, Math.max(0, x|0)))*4; return rgba[i]*0.3+rgba[i+1]*0.59+rgba[i+2]*0.11; };
  for (let b = 0.1; b <= 0.9001; b += 0.8/59) for (let a = 0.1; a <= 0.9001; a += 0.8/39)
    v.push(at((1-b)*((1-a)*tl[0]+a*tr[0])+b*((1-a)*bl[0]+a*br[0]), (1-b)*((1-a)*tl[1]+a*tr[1])+b*((1-a)*bl[1]+a*br[1])));
  const med = v.slice().sort((x, y) => x-y)[v.length >> 1]; return 100*v.filter(x => x < med-28).length/v.length;
}

/* ---------- cleaning up a page ---------- */
function estimateBg(m) {
  const small = new cv.Mat(), k = cv.getStructuringElement(cv.MORPH_ELLIPSE, new cv.Size(7, 7)), bg = new cv.Mat();
  cv.resize(m, small, new cv.Size(Math.max(8, Math.round(m.cols/4)), Math.max(8, Math.round(m.rows/4))), 0, 0, cv.INTER_AREA);
  cv.dilate(small, small, k); cv.medianBlur(small, small, 15);
  cv.resize(small, bg, new cv.Size(m.cols, m.rows), 0, 0, cv.INTER_LINEAR);
  small.delete(); k.delete(); return bg;
}
function levels(m, lo, hi) { const a = 255/(hi-lo); m.convertTo(m, -1, a, -lo*a); }
// make thin, faint pen and print strokes thicker and darker
function inkBolder(m, px) { if (!px) return; const k = cv.getStructuringElement(cv.MORPH_RECT, new cv.Size(px+1, px+1)); cv.erode(m, m, k); k.delete(); }
function sharpen(m, amt, sigma) { const b = new cv.Mat(); cv.GaussianBlur(m, b, new cv.Size(0, 0), sigma || 1.4); cv.addWeighted(m, 1+amt, b, -amt, 0, m); b.delete(); }
// real width/height of the paper, corrected for a tilted phone. cam = whole camera picture {w,h} and where this piece sits in it {x,y}
function trueRatio(q, cam) {
  const f = LENS*Math.max(cam.w, cam.h), P = q.map(p => [(p[0]+cam.x-cam.w/2)/f, (p[1]+cam.y-cam.h/2)/f]), [a, b, c, d] = P;
  const flat = (dist(q[0], q[1])+dist(q[2], q[3]))/(dist(q[1], q[2])+dist(q[3], q[0]));
  const dx1 = b[0]-c[0], dx2 = d[0]-c[0], sx = a[0]-b[0]+c[0]-d[0], dy1 = b[1]-c[1], dy2 = d[1]-c[1], sy = a[1]-b[1]+c[1]-d[1], den = dx1*dy2-dx2*dy1;
  if (Math.abs(den) < 1e-9) return flat;
  const g = (sx*dy2-dx2*sy)/den, h = (dx1*sy-sx*dy1)/den;
  const u = [b[0]-a[0]+g*b[0], b[1]-a[1]+g*b[1], g], v = [d[0]-a[0]+h*d[0], d[1]-a[1]+h*d[1], h], r = Math.hypot(...u)/Math.hypot(...v);
  return isFinite(r) && r/flat < 1.8 && flat/r < 1.8 ? r : flat;
}
function pageSize(q, cam, o) {
  if (o && o.whole) {                                                             // screenshot: its own shape, never blown up
    const w = (dist(q[0], q[1])+dist(q[2], q[3]))/2, h = (dist(q[1], q[2])+dist(q[3], q[0]))/2, s = Math.min(1, Math.max(MAX_OUT/Math.max(w, h), 1000/Math.min(w, h)));
    return [Math.max(16, Math.round(w*s)), Math.max(16, Math.round(h*s))];
  }
  let r = trueRatio(q, cam), wide = r > 1, k = wide ? r : 1/r, best = null, bd = 0.075;
  for (const c of SHAPES) { const d = Math.abs(k-c)/c; if (d < bd) { bd = d; best = c; } }
  if (best) k = best;
  if (o && o.width) {                                                             // {receipt, page}: narrow side in px, at most 2x what the camera saw, 12 MP
    const real = Math.min(dist(q[0], q[1])+dist(q[2], q[3]), dist(q[1], q[2])+dist(q[3], q[0]))/2;
    let S = Math.min(k >= 1.9 ? o.width.receipt : o.width.page, real*2); S = Math.min(S, Math.sqrt(12e6/k)); const L = Math.max(16, Math.round(S*k)); S = Math.max(16, Math.round(S)); return wide ? [L, S] : [S, L];
  }
  let L = MAX_OUT, S = L/k;
  if (S < 1000) { S = 1000; L = Math.min(4400, S*k); S = L/k; }                  // long receipts: keep the narrow side sharp
  L = Math.max(16, Math.round(L)); S = Math.max(16, Math.round(S)); return wide ? [L, S] : [S, L];
}
// returns {data (RGBA), w, h}
// a sliver of table along the very edge of the page becomes paper; a dark page or picture that reaches the edge is left alone
function cleanEdges(m) {
  const d = m.data, W = m.cols, H = m.rows, C = m.channels(), band = Math.round(Math.max(W, H)*0.011), near = 4, dark = 205;
  const lum = i => C === 1 ? d[i] : (d[i]*0.3+d[i+1]*0.59+d[i+2]*0.11), white = i => { for (let c = 0; c < C; c++) d[i+c] = 255; };
  const line = (start, step) => {
    let k = 0; while (k < near && lum(start+k*step) >= dark) k++;
    if (k === near) return;
    let e = k; while (e < band && lum(start+e*step) < dark) e++;
    if (e < band) for (let j = 0; j < Math.min(band, e+2); j++) white(start+j*step);
  };
  for (let y = 0; y < H; y++) { line(y*W*C, C); line((y*W+W-1)*C, -C); }
  for (let x = 0; x < W; x++) { line(x*C, W*C); line(((H-1)*W+x)*C, -W*C); }
}
// share of dark pixels on the finished page, edges ignored: blank ~0 %, one signature line ~0.5 %, a receipt ~4 %
function inkOn(m) {
  const g = new cv.Mat(), s = new cv.Mat(), k = Math.min(1, 600/Math.max(m.cols, m.rows)); if (m.channels() === 1) m.copyTo(g); else cv.cvtColor(m, g, cv.COLOR_RGB2GRAY);
  cv.resize(g, s, new cv.Size(Math.max(1, Math.round(m.cols*k)), Math.max(1, Math.round(m.rows*k))), 0, 0, cv.INTER_AREA);
  const w = s.cols, h = s.rows, d = s.data, mx = Math.round(w*0.06), my = Math.round(h*0.06); let dark = 0, n = 0;
  for (let y = my; y < h-my; y++) for (let x = mx; x < w-mx; x++) { n++; if (d[y*w+x] < 140) dark++; }
  g.delete(); s.delete(); return n ? 100*dark/n : 100;
}
function renderPage(rgba, w, h, quad, cam, rot, filter, o) {
  const whole = !!(o && o.whole);
  const [W, H] = pageSize(quad, cam || {w, h, x: 0, y: 0}, o);
  const src = cv.matFromImageData({data: rgba, width: w, height: h}), dst = new cv.Mat();
  const mid = center(quad), cutin = whole ? quad : quad.map(p => [p[0]+(mid[0]-p[0])*0.004, p[1]+(mid[1]-p[1])*0.004]);   // a hair inside the edge
  const from = cv.matFromArray(4, 1, cv.CV_32FC2, cutin.flat()), to = cv.matFromArray(4, 1, cv.CV_32FC2, [0,0, W-1,0, W-1,H-1, 0,H-1]), Mx = cv.getPerspectiveTransform(from, to);
  cv.warpPerspective(src, dst, Mx, new cv.Size(W, H), cv.INTER_CUBIC, cv.BORDER_REPLICATE, new cv.Scalar());
  [src, from, to, Mx].forEach(m => m.delete());
  let out = new cv.Mat();
  if (filter === 'bw') {                              // black & white, like an office scanner
    cv.cvtColor(dst, out, cv.COLOR_RGBA2GRAY); const bg = estimateBg(out); cv.divide(out, bg, out, 255); bg.delete();
    cv.GaussianBlur(out, out, new cv.Size(3, 3), 0); sharpen(out, 1.6, 1.3); inkBolder(out, FILTER.ink); levels(out, ...FILTER.bw);
  } else if (filter === 'gray') {                     // grayscale with strong contrast
    cv.cvtColor(dst, out, cv.COLOR_RGBA2GRAY); const bg = estimateBg(out); cv.divide(out, bg, out, 255); bg.delete();
    sharpen(out, 1.2, 1.3); inkBolder(out, 1); levels(out, ...FILTER.gray);
  } else if (filter === 'color') {                    // color with white paper
    cv.cvtColor(dst, out, cv.COLOR_RGBA2RGB); const bg = estimateBg(out); cv.divide(out, bg, out, 255); bg.delete();
    sharpen(out, 0.7, 1.4); levels(out, ...FILTER.color);
  } else if (filter === 'receipt') {                  // small gray file; faded thermal print is made darker and nothing is erased
    cv.cvtColor(dst, out, cv.COLOR_RGBA2GRAY); const bg = estimateBg(out); cv.divide(out, bg, out, 255); bg.delete(); sharpen(out, 0.7, 1.4);
    const lut = new Uint8Array(256), d = out.data; for (let i = 0; i < 256; i++) lut[i] = Math.round(255*Math.pow(Math.min(1, Math.max(0, (i-25)/200)), 2.3));
    for (let i = 0; i < d.length; i++) d[i] = lut[d[i]];
  } else { cv.cvtColor(dst, out, cv.COLOR_RGBA2RGB); if (!whole) sharpen(out, 0.4, 1.2); }
  dst.delete(); if (filter !== 'original' && !whole) cleanEdges(out); const ink = inkOn(out);
  if (rot) { const r = new cv.Mat(); cv.rotate(out, r, [cv.ROTATE_90_CLOCKWISE, cv.ROTATE_180, cv.ROTATE_90_COUNTERCLOCKWISE][rot-1]); out.delete(); out = r; }
  const pack = m => { const o = new cv.Mat(); cv.cvtColor(m, o, m.channels() === 1 ? cv.COLOR_GRAY2RGBA : cv.COLOR_RGB2RGBA); const d = new Uint8ClampedArray(o.data); const r = {data: d, w: o.cols, h: o.rows}; o.delete(); return r; };
  const big = pack(out), ts = 360/Math.max(out.cols, out.rows), t = new cv.Mat();
  cv.resize(out, t, new cv.Size(Math.max(1, Math.round(out.cols*ts)), Math.max(1, Math.round(out.rows*ts))), 0, 0, cv.INTER_AREA);
  big.tn = pack(t); big.ink = ink; t.delete(); out.delete(); return big;
}

/* ---------- pictures <-> pixels inside the worker (newer phones); older phones do this step on the main thread ---------- */
const CAN_DECODE = IN_WORKER && typeof OffscreenCanvas === 'function' && typeof createImageBitmap === 'function' && (() => { try { return !!new OffscreenCanvas(2, 2).getContext('2d'); } catch (e) { return false; } })();
async function toJpeg(r, q) {
  const c = new OffscreenCanvas(r.w, r.h); c.getContext('2d').putImageData(new ImageData(r.data, r.w, r.h), 0, 0);
  const b = await c.convertToBlob({type: 'image/jpeg', quality: q}); c.width = c.height = 1; return b;
}
// the piece of the photo that holds the page
function cutBox(q, W, H) {
  const xs = q.map(p => p[0]), ys = q.map(p => p[1]), x = Math.max(0, Math.floor(Math.min(...xs)-4)), y = Math.max(0, Math.floor(Math.min(...ys)-4));
  return {x, y, w: Math.max(2, Math.min(W, Math.ceil(Math.max(...xs)+4))-x), h: Math.max(2, Math.min(H, Math.ceil(Math.max(...ys)+4))-y)};
}
async function handle(m) {
  if (m.op === 'find') {
    const q = findPage(m.data, m.w, m.h, m.live); if (!q || !m.live) return {q, fp: null};
    const fp = fingerprint(m.data, m.w, m.h, q); fp.ink = inkSeen(m.data, m.w, m.h, q); return {q, fp};
  }
  if (m.op === 'render') {                           // pixels in, pixels out
    const r = renderPage(m.data, m.w, m.h, m.quad, m.cam, m.rot, m.filter, m.o); return {big: {data: r.data, w: r.w, h: r.h}, tn: r.tn, ink: r.ink};
  }
  if (m.op === 'renderBlob') {                       // photo file in, finished page file out
    if (!CAN_DECODE) return {unsupported: true};
    const bmp = await createImageBitmap(m.blob), W = bmp.width, H = bmp.height, b = cutBox(m.quad, W, H), c = new OffscreenCanvas(b.w, b.h), g = c.getContext('2d', {willReadFrequently: true});
    g.drawImage(bmp, -b.x, -b.y); bmp.close(); const px = g.getImageData(0, 0, b.w, b.h).data; c.width = c.height = 1;
    const cam = m.cam || {w: W, h: H, x: 0, y: 0}, r = renderPage(px, b.w, b.h, m.quad.map(p => [p[0]-b.x, p[1]-b.y]), {w: cam.w, h: cam.h, x: cam.x+b.x, y: cam.y+b.y}, m.rot, m.filter, m.o);
    return {blob: await toJpeg(r, m.quality), w: r.w, h: r.h, tnBlob: await toJpeg(r.tn, 0.72), ink: r.ink};
  }
  throw new Error('unknown op');
}
async function boot(getCv) {
  const start = Date.now();
  while (Date.now()-start < 60000) {
    let c = getCv();
    if (c && !c.Mat && typeof c.then === 'function') { c = await Promise.race([c, new Promise(r => setTimeout(() => r(null), 50))]); }
    if (c && c.Mat && c.getPerspectiveTransform) { cv = c; return true; }
    await new Promise(r => setTimeout(r, 40));
  }
  return false;
}
if (IN_WORKER) {
  let chain = Promise.resolve();
  root.onmessage = e => {
    const m = e.data;
    chain = chain.then(async () => {
      try {
        if (m.op === 'boot') { if (!cv) { importScripts(m.lib); if (!await boot(() => root.cv)) throw new Error('engine'); } root.postMessage({id: m.id, r: {decode: CAN_DECODE}}); return; }
        const r = await handle(m), tr = []; if (r.big) tr.push(r.big.data.buffer, r.tn.data.buffer);
        root.postMessage({id: m.id, r}, tr);
      } catch (err) { root.postMessage({id: m.id, err: String(err && err.message || err)}); }
    });
  };
  return;
}

/* =====================================================================
   THE APP'S SIDE (window.Scan)
   ===================================================================== */
const ME = document.currentScript ? document.currentScript.src : 'scan.js', MAX_SRC = 3840;
const sleep = ms => new Promise(r => setTimeout(r, ms));
let LIB = 'lib/opencv.js';                                    // the big scanner library; Scan.lib changes it

/* ---------- pictures ---------- */
function toBlob(c, q) { return new Promise(r => { try { c.toBlob(r, 'image/jpeg', q); } catch (e) { r(null); } }); }
function drop(c) { if (c) { c.width = 1; c.height = 1; } }    // give the picture's memory back right away (iPhones run out otherwise)
// make a picture file; if the phone is short of memory, try again, then smaller. null when it can't
async function safeJpeg(c, q) {
  let b = await toBlob(c, q); if (b && b.size > 100) return {blob: b, scale: 1};
  await sleep(150); b = await toBlob(c, q); if (b && b.size > 100) return {blob: b, scale: 1};
  const k = 0.6, s = document.createElement('canvas'); s.width = Math.round(c.width*k); s.height = Math.round(c.height*k); s.getContext('2d').drawImage(c, 0, 0, s.width, s.height);
  b = await toBlob(s, q); drop(s); return b && b.size > 100 ? {blob: b, scale: k} : null;
}
function loadImg(src) { return new Promise((res, rej) => { const i = new Image(); i.onload = () => res(i); i.onerror = () => rej(new Error('picture')); i.src = src; }); }
async function toCanvas(blob, max) {
  const url = URL.createObjectURL(blob);
  try {
    const img = await loadImg(url), w = img.naturalWidth, h = img.naturalHeight, s = max ? Math.min(1, max/Math.max(w, h)) : 1, c = document.createElement('canvas');
    c.width = Math.round(w*s); c.height = Math.round(h*s); c.getContext('2d').drawImage(img, 0, 0, c.width, c.height); return c;
  } finally { URL.revokeObjectURL(url); }
}
// a picked photo -> {canvas, blob}; null when it can't be opened
async function openPhoto(file) {
  let c = null, j = null; try { c = await toCanvas(file, MAX_SRC); j = await safeJpeg(c, 0.92); } catch (e) {}
  if (!j) { drop(c); return null; }
  if (j.scale !== 1) { drop(c); c = await toCanvas(j.blob); }
  return {canvas: c, blob: j.blob};
}
function pixels(c, x = 0, y = 0, w = c.width, h = c.height) { return c.getContext('2d').getImageData(x, y, w, h).data; }
function defaultQuad(w, h, inset = 0.04) { const x = w*inset, y = h*inset; return [[x, y], [w-x, y], [w-x, h-y], [x, h-y]]; }

/* ---------- the engine: on its own thread, or here when the phone can't do that ---------- */
const Eng = {w: null, mode: null, decode: false, n: 0, wait: new Map(), starting: null, restarts: 0, noWorker: false, failedAt: -1e9};
function addScript(src) { return new Promise((res, rej) => { const s = document.createElement('script'); s.src = src; s.onload = res; s.onerror = () => { s.remove(); rej(new Error('load')); }; document.head.appendChild(s); }); }
function start() {
  if (Eng.starting) return Eng.starting;
  return Eng.starting = (async () => {
    const lib = new URL(LIB, document.baseURI).href;
    if (typeof Worker === 'function' && !Eng.noWorker) {
      try {
        const w = Eng.w = new Worker(ME);
        w.onmessage = e => { const p = Eng.wait.get(e.data.id); if (!p) return; Eng.wait.delete(e.data.id); clearTimeout(p.t); e.data.err ? p.rej(new Error(e.data.err)) : p.res(e.data.r); };
        w.onerror = () => { if (Eng.w === w) killWorker(); };
        const r = await post({op: 'boot', lib}, [], 180000); Eng.decode = r.decode; Eng.mode = 'worker'; return true;
      } catch (e) { killWorker(); }
    }
    try { if (!(window.cv && window.cv.Mat)) await addScript(lib); if (await boot(() => window.cv)) { Eng.mode = 'main'; return true; } } catch (e) {}
    Eng.starting = null; Eng.failedAt = performance.now(); return false;
  })();
}
// true when the scanner is ready; gives up waiting after ms (loading goes on in the background)
async function ready(ms = 60000) { return Eng.mode ? true : Promise.race([start(), sleep(ms).then(() => !!Eng.mode)]); }
function post(m, transfer, ms) {
  return new Promise((res, rej) => {
    if (!Eng.w) { rej(new Error('gone')); return; }
    const id = ++Eng.n, t = setTimeout(() => { Eng.wait.delete(id); rej(new Error('slow')); killWorker(); }, ms);
    Eng.wait.set(id, {res, rej, t}); m.id = id; Eng.w.postMessage(m, transfer || []);
  });
}
function killWorker() {                                       // the phone stopped it, or it hangs: a fresh one starts with the next request
  if (Eng.w) { Eng.w.terminate(); Eng.w = null; }
  const all = [...Eng.wait.values()]; Eng.wait.clear(); all.forEach(p => { clearTimeout(p.t); p.rej(new Error('gone')); });
  if (Eng.mode === 'worker') { Eng.mode = null; Eng.starting = null; if (++Eng.restarts > 3) Eng.noWorker = true; }
}
async function ask(m, transfer, ms = 30000) {
  if (!Eng.mode && !await start()) throw new Error('engine');
  return Eng.mode === 'worker' ? post(m, transfer, ms) : handle(m);
}
// page corners in a picture, or null. strict: only when it really looks like paper
async function find(canvas, strict) {
  const s = Math.min(1, (strict ? 640 : 1000)/Math.max(canvas.width, canvas.height)), c = document.createElement('canvas');
  c.width = Math.round(canvas.width*s); c.height = Math.round(canvas.height*s); c.getContext('2d', {willReadFrequently: true}).drawImage(canvas, 0, 0, c.width, c.height);
  const px = pixels(c), w = c.width, h = c.height; drop(c);
  const r = await ask({op: 'find', data: px, w, h, live: !!strict}, [px.buffer], 15000); return r.q ? r.q.map(p => [p[0]/s, p[1]/s]) : null;
}
// photo + corners -> finished page {blob, w, h, tn: small preview, ink}
async function render(p, filter, o) {
  const quality = (o && o.quality) || (filter === 'original' ? 0.88 : 0.8), opt = {whole: !!p.whole, width: o && o.width || null};
  if (!Eng.mode && !await start()) throw new Error('engine');
  if (Eng.mode === 'worker' && Eng.decode) {
    try { const r = await ask({op: 'renderBlob', blob: p.src, quad: p.quad, cam: p.cam || null, rot: p.rot || 0, filter, quality, o: opt}); if (r.blob) return {blob: r.blob, w: r.w, h: r.h, tn: r.tnBlob, ink: r.ink}; }
    catch (e) { if (String(e.message) === 'engine') throw e; Eng.decode = false; if (!Eng.mode && !await start()) throw e; }
  }
  const url = URL.createObjectURL(p.src); let img; try { img = await loadImg(url); } finally { URL.revokeObjectURL(url); }
  const W = img.naturalWidth, H = img.naturalHeight, b = cutBox(p.quad, W, H), c = document.createElement('canvas'); c.width = b.w; c.height = b.h; c.getContext('2d').drawImage(img, -b.x, -b.y);
  const px = pixels(c), cam = p.cam || {w: W, h: H, x: 0, y: 0}; drop(c);
  const r = await ask({op: 'render', data: px, w: b.w, h: b.h, quad: p.quad.map(a => [a[0]-b.x, a[1]-b.y]), cam: {w: cam.w, h: cam.h, x: cam.x+b.x, y: cam.y+b.y}, rot: p.rot || 0, filter, o: opt}, [px.buffer]);
  const file = async (d, q) => { const k = document.createElement('canvas'); k.width = d.w; k.height = d.h; k.getContext('2d').putImageData(new ImageData(d.data, d.w, d.h), 0, 0); const f = await toBlob(k, q); drop(k); if (!f) throw new Error('memory'); return f; };
  return {blob: await file(r.big, quality), w: r.big.w, h: r.big.h, tn: await file(r.tn, 0.72), ink: r.ink};
}

/* ---------- PDF: each page is one JPEG. Nothing is re-compressed, so it is instant even for 50 pages ---------- */
function makePdf(pages, o = {}) {
  const enc = new TextEncoder(), parts = [], off = []; let pos = 0;
  const add = x => { const u = typeof x === 'string' ? enc.encode(x) : x; parts.push(u); pos += u.size !== undefined ? u.size : u.length; };
  const obj = (n, body) => { off[n] = pos; add(`${n} 0 obj\n`); body(); add('\nendobj\n'); };
  const hex = s => '<FEFF'+Array.from({length: s.length}, (_, i) => s.charCodeAt(i).toString(16).toUpperCase().padStart(4, '0')).join('')+'>';
  add('%PDF-1.4\n'); add(new Uint8Array([37, 226, 227, 207, 211, 10]));
  const N = pages.length, first = 4;
  obj(1, () => add('<< /Type /Catalog /Pages 2 0 R >>'));
  obj(2, () => add(`<< /Type /Pages /Count ${N} /Kids [${pages.map((_, i) => `${first+i*3} 0 R`).join(' ')}] >>`));
  obj(3, () => add(`<< /Title ${hex(o.title || 'Scan')} /Creator ${hex(o.app || 'Scanner')} >>`));
  pages.forEach((p, i) => {
    const r = Math.max(p.w, p.h)/Math.min(p.w, p.h), card = Math.abs(r-85.6/53.98) < 0.02;
    const short = o.receipt !== 0 && r >= (o.receipt || 2) ? 227 : card ? (o.card || 153) : o.page || (Math.abs(r-297/210) < 0.01 ? 595 : 612);   // 80 mm receipt, ID card, A4 or Letter
    const pw = p.w <= p.h ? short : Math.round(short*p.w/p.h), ph = p.w <= p.h ? Math.round(short*p.h/p.w) : short, n = first+i*3, c = `q ${pw} 0 0 ${ph} 0 0 cm /Im0 Do Q`;
    obj(n, () => add(`<< /Type /Page /Parent 2 0 R /MediaBox [0 0 ${pw} ${ph}] /Resources << /XObject << /Im0 ${n+2} 0 R >> >> /Contents ${n+1} 0 R >>`));
    obj(n+1, () => add(`<< /Length ${c.length} >>\nstream\n${c}\nendstream`));
    obj(n+2, () => { add(`<< /Type /XObject /Subtype /Image /Width ${p.w} /Height ${p.h} /ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length ${p.blob.size} >>\nstream\n`); add(p.blob); add('\nendstream'); });
  });
  const total = first+N*3, x = pos;
  add(`xref\n0 ${total}\n0000000000 65535 f \n`+Array.from({length: total-1}, (_, i) => String(off[i+1]).padStart(10, '0')+' 00000 n \n').join('')+`trailer\n<< /Size ${total} /Root 1 0 R /Info 3 0 R >>\nstartxref\n${x}\n%%EOF\n`);
  return new Blob(parts, {type: 'application/pdf'});
}

/* ---------- pages of one scan: finished in the background, also while the camera is open ----------
   o.doc()       the current scan {pages, filter, pdf, gen, failed}
   o.show()      something changed on screen          o.camOpen()  is the live camera open?
   o.pdf         PDF options                          o.render     options for render()
   o.blank(n, all)  n blank pages were taken out (all = every page looks blank, nothing removed); leave out to keep blanks
   o.simple(p, filter)  optional: finish a page without the engine, when it can't load within o.patience ms (doc.simple becomes true, o.wentSimple() is told)
   o.fail(why)   'engine' or 'page'                                                                    */
const BLANK_INK = 0.1;
let uid = 1;
function newPage(src, quad, cam, preview, whole) { return {id: uid++, src, quad, cam: cam || null, rot: 0, whole: !!whole, out: null, thumb: null, tn: null, w: 0, h: 0, ver: 0, blank: false, preview: preview || null}; }
function dirty(p) { p.out = null; p.ver++; }                  // the finished page must be made again
function clear(d) { d.pages.forEach(p => { if (p.thumb) URL.revokeObjectURL(p.thumb); p.thumb = null; }); }
function pager(o) {
  const P = {working: false};
  const goSimple = d => { d.simple = true; if (o.wentSimple) o.wentSimple(); };
  // blank pages waiting to be taken out: only when a real page is left, and not while more are being taken
  const blanks = d => { if (!o.blank || o.camOpen()) return 0; const n = d.pages.filter(x => x.out && x.blank).length; return n && (n < d.pages.length || !d.warned) ? n : 0; };
  P.changed = () => { const d = o.doc(); d.pdf = null; d.failed = false; d.gen++; o.show(); P.kick(); };
  P.kick = async () => {
    if (P.working) return; P.working = true; let tries = 0;
    try {
      while (true) {
        while (o.camOpen() && Eng.mode === 'main') await sleep(150);                     // no separate thread: keep the camera smooth, finish after Done
        const d = o.doc(), p = d.pages.find(x => x.src && !x.out);
        if (p) {
          if (o.simple && !d.simple && !Eng.mode && !await ready(o.patience || 25000)) { if (o.doc() === d) goSimple(d); continue; }
          const ver = p.ver, f = d.filter, simple = d.simple; let r;
          try { r = simple && o.simple ? await o.simple(p, f) : await render(p, f, o.render); tries = 0; }
          catch (e) {
            if (o.doc() !== d) continue;
            if (String(e.message) === 'engine' && o.simple && !d.simple) { goSimple(d); continue; }
            if (++tries > 2 || String(e.message) === 'engine') throw e; await sleep(200); continue;
          }
          if (d !== o.doc() || p.ver !== ver || d.filter !== f || !d.pages.includes(p)) continue;   // changed meanwhile: do it again
          if (p.thumb) URL.revokeObjectURL(p.thumb);
          p.out = r.blob; p.w = r.w; p.h = r.h; p.tn = r.tn; p.thumb = URL.createObjectURL(r.tn || r.blob); p.blank = !p.whole && f !== 'original' && r.ink !== undefined && r.ink < BLANK_INK;
          o.show(); continue;
        }
        if (d.pages.length && d.pages.every(x => x.out) && (!d.pdf || blanks(d))) {
          const n = blanks(d);
          if (n && n < d.pages.length) { d.pages.forEach(x => { if (x.blank && x.thumb) URL.revokeObjectURL(x.thumb); }); d.pages = d.pages.filter(x => !x.blank); d.gen++; o.blank(n, false); }
          else if (n) { d.warned = true; o.blank(n, true); }
          const gen = d.gen; d.pdf = makePdf(d.pages.map(x => ({blob: x.out, w: x.w, h: x.h})), o.pdf); o.show(); if (gen !== o.doc().gen) continue;
        }
        const n = o.doc(); if (n.pages.some(x => x.src && !x.out) || (n.pages.length && n.pages.every(x => x.out) && (!n.pdf || blanks(n)))) continue;
        break;
      }
    } catch (e) { console.error(e); o.doc().failed = true; o.show(); o.fail(String(e.message) === 'engine' ? 'engine' : 'page'); }
    P.working = false;
  };
  // waits until the PDF is there; false when a page couldn't be finished
  P.wait = async () => {
    const d = o.doc(); if (!d.pages.length) return false;
    d.failed = false; P.kick();
    while (d === o.doc() && !d.failed && (P.working || d.pages.some(p => !p.src))) await sleep(30);
    return d === o.doc() && !!d.pdf;
  };
  return P;
}

/* ---------- live camera: finds the page while you aim, snaps when steady ----------
   o.video, o.poly (<polygon>), o.box (the camera screen), o.flash   elements (functions)
   o.auto()          snap by itself?                     o.skipBlank   don't snap an empty sheet by itself
   o.scan()          the current scan object (a page is thrown away when it changes)
   o.hint(state)     start | wait | point | lost | tap | hold | blank | next | same
   o.snapped(small)  a page was taken: add it, return it (its picture follows)
   o.ready(page, {src, quad, cam})   the picture is ready; page is null when one page is taken again
   o.failed(page)    out of memory: take the page away   o.closed(why)  the camera could not start ('denied' | 'failed')
   o.busy(on)        optional                                                                                        */
// check size (px), pause between checks (ms), how long to hold still (ms / checks), allowed wobble, "same page" likeness
const LIVE = {frame: 400, gap: 25, steadyMs: 190, steady: 3, move: 0.014, same: 0.72, back: 0.86};
function lineUp(q, ref) { let b = q, bd = 1e9; for (let k = 0; k < 4; k++) { const r = [0, 1, 2, 3].map(i => q[(i+k)%4]), d = r.reduce((a, p, i) => a+dist(p, ref[i]), 0); if (d < bd) { bd = d; b = r; } } return b; }
// 1 = the same page, near 0 = another one (a small shift, or the page turned around, is still the same page)
function alike(a, b) {
  if (!a || !b) return 0; if (a.e < 1.5 && b.e < 1.5) return 1;
  let best = -1; const W = a.w, H = a.h;
  for (const flip of [false, true]) for (let sy = -1; sy <= 1; sy++) for (let sx = -1; sx <= 1; sx++) {
    let ab = 0, aa = 0, bb = 0;
    for (let y = 2; y < H-2; y++) for (let x = 2; x < W-2; x++) { const p = a.f[y*W+x], X = x+sx, Y = y+sy, q = flip ? b.f[(H-1-Y)*W+(W-1-X)] : b.f[Y*W+X]; ab += p*q; aa += p*p; bb += q*q; }
    const s = ab/(Math.sqrt(aa*bb)+1e-6); if (s > best) best = s;
  }
  return best;
}
// how sharp a piece of the picture is (at full size, so real blur shows)
function sharpness(c, cx, cy) {
  const n = Math.min(384, c.width, c.height), x0 = Math.max(0, Math.min(c.width-n, Math.round(cx-n/2))), y0 = Math.max(0, Math.min(c.height-n, Math.round(cy-n/2))), d = pixels(c, x0, y0, n, n);
  let s = 0, k = 0; for (let y = 2; y < n-2; y += 2) for (let x = 2; x < n-2; x += 2) { const i = (y*n+x)*4+1, l = 4*d[i]-d[i-8]-d[i+8]-d[i-n*8]-d[i+n*8]; s += l*l; k++; }
  return s/k;
}
function camera(o) {
  const C = {open: false, one: false, unavailable: false, snapping: false, stream: null}, small = document.createElement('canvas');
  let token = 0, timer = null, raf = 0, wake = null, bigA = null, bigB = null, box = null, hint = '', ts = 0, L;
  const reset = () => { L = {quad: null, shown: null, seen: 0, checks: 0, since: 0, lost: 0, lostAt: performance.now(), armed: true, fp: null, last: null, fpWait: false, gone: false, news: 0, same: false, empty: false}; }; reset();
  const freeBig = () => { drop(bigA); drop(bigB); bigA = bigB = null; };
  C.supported = () => !C.unavailable && !!(navigator.mediaDevices && navigator.mediaDevices.getUserMedia);

  async function startStream(tk) {                            // 'ok', 'denied', 'failed', or 'stale' when the camera was closed meanwhile
    const tries = [{audio: false, video: {facingMode: {ideal: 'environment'}, width: {ideal: 3840}, height: {ideal: 2160}}}, {audio: false, video: {facingMode: 'environment'}}, {audio: false, video: true}];
    let st = null, denied = false;
    for (const c of tries) {
      try { st = await navigator.mediaDevices.getUserMedia(c); } catch (e) { if (e && (e.name === 'NotAllowedError' || e.name === 'SecurityError')) denied = true; }
      if (tk !== token) { if (st) st.getTracks().forEach(x => x.stop()); return 'stale'; }
      if (st || denied) break;
    }
    if (!st) return denied ? 'denied' : 'failed';
    C.stream = st;
    const tr = st.getVideoTracks()[0]; tr.onended = () => { if (C.stream === st && C.open && !document.hidden) resume(); };   // the phone took the camera away (a call, another app)
    try { tr.applyConstraints({advanced: [{focusMode: 'continuous'}]}).catch(() => {}); } catch (e) {}
    const v = o.video(); v.srcObject = st; v.play().catch(() => {});
    if (navigator.wakeLock) navigator.wakeLock.request('screen').then(w => { if (C.stream === st) wake = w; else w.release(); }).catch(() => {});     // keep the screen on while scanning
    return 'ok';
  }
  function stop() {
    token++; clearTimeout(timer); timer = null; cancelAnimationFrame(raf); raf = 0;
    if (wake) { wake.release().catch(() => {}); wake = null; }
    if (C.stream) { C.stream.getTracks().forEach(x => x.stop()); C.stream = null; const v = o.video(); if (v) v.srcObject = null; }
    if (!C.snapping) freeBig();
    L.quad = L.shown = null;
  }
  async function run() {
    const tk = ++token, r = await startStream(tk);
    if (r === 'stale' || tk !== token) return;
    if (r !== 'ok') { C.unavailable = true; if (r === 'failed') setTimeout(() => { C.unavailable = false; }, 60000); C.open = false; o.closed(r); return; }   // busy camera: try the live one again later
    C.draw(); raf = requestAnimationFrame(glide); next();
  }
  function resume() { const f = L.last; stop(); reset(); if (f) { L.last = f; L.armed = false; L.gone = true; } C.draw(); run(); }
  // one: take a single page again
  C.show = one => { if (C.open) return; C.open = true; C.one = !!one; reset(); hint = ''; start(); C.draw(); run(); };
  C.close = () => { if (!C.open && !C.stream) return; C.open = false; stop(); };
  C.touch = () => { L.checks = 0; L.since = 0; C.draw(); };   // the Auto switch was tapped
  document.addEventListener('visibilitychange', () => { if (!C.open) return; if (document.hidden) stop(); else if (!C.stream) resume(); });
  window.addEventListener('resize', () => { box = null; });

  function next() { clearTimeout(timer); timer = setTimeout(tick, LIVE.gap); }
  async function tick() {
    const tk = token, v = o.video(); if (!C.stream || !C.open || !v) return;
    if (v.readyState < 2 || !v.videoWidth || !Eng.mode) { if (!Eng.mode && performance.now()-Eng.failedAt > 3000) start(); C.draw(); clearTimeout(timer); timer = setTimeout(tick, 80); return; }
    const k = LIVE.frame/Math.max(v.videoWidth, v.videoHeight), w = Math.round(v.videoWidth*k), h = Math.round(v.videoHeight*k); let r = null;
    try {
      if (small.width !== w || small.height !== h) { small.width = w; small.height = h; }
      small.getContext('2d', {willReadFrequently: true}).drawImage(v, 0, 0, w, h); const px = pixels(small); r = await ask({op: 'find', data: px, w, h, live: true}, [px.buffer], 8000);
    } catch (e) {}
    if (tk !== token || !C.open) return;
    if (r) found(r.q && r.q.map(p => [p[0]/w, p[1]/h]), r.fp);
    if (tk === token && C.open) next();
  }
  function found(q, fp) {
    const now = performance.now();
    if (!q) {
      L.checks = 0; L.since = 0; L.empty = false; if (!L.lost++) L.lostAt = L.lostAt || now;
      if (L.lost >= 4) L.quad = L.shown = null;
      if (L.lost >= 6) L.gone = true;                         // the page was taken away
      C.draw(); return;
    }
    let calm = false;
    if (L.quad) { q = lineUp(q, L.quad); const mv = Math.max(...q.map((p, i) => dist(p, L.quad[i]))); calm = mv < LIVE.move; if (mv < 0.1) q = q.map((p, i) => [L.quad[i][0]*0.4+p[0]*0.6, L.quad[i][1]*0.4+p[1]*0.6]); }
    L.quad = q; L.fp = fp; L.seen = now; L.lost = 0; L.lostAt = 0;
    if (calm) { L.checks++; if (!L.since) L.since = now; } else { L.checks = 0; L.since = 0; }
    if (!L.armed && calm) {
      if (L.fpWait) { L.last = fp; L.fpWait = false; }        // taken by hand before the page was recognized: remember it now
      const like = alike(fp, L.last);
      if (like < (L.gone ? LIVE.back : LIVE.same)) L.news++; else L.news = 0;
      L.same = L.gone && !L.news;
      if (L.news >= 2) { L.armed = true; L.same = false; L.gone = false; L.checks = 0; L.since = now; }
    }
    const steady = L.checks >= LIVE.steady && now-L.since >= LIVE.steadyMs;
    L.empty = !!o.skipBlank && L.armed && L.checks >= LIVE.steady && fp.ink < 0.05;
    C.draw();
    if (o.auto() && L.armed && steady && !L.empty) C.snap();
  }
  function glide(t) {                                          // the outline glides to where the page is
    if (!C.open || !C.stream) { raf = 0; return; }
    const v = o.video(), g = o.poly();
    if (L.quad && v && g) {
      const k = L.shown ? 1-Math.exp(-Math.min(60, t-(ts || t))/55) : 1;
      L.shown = L.shown ? lineUp(L.shown, L.quad).map((p, i) => [p[0]+(L.quad[i][0]-p[0])*k, p[1]+(L.quad[i][1]-p[1])*k]) : L.quad.map(p => p.slice());
      const r = box || (box = o.box().getBoundingClientRect()), vw = v.videoWidth || 1, vh = v.videoHeight || 1, s = Math.max(r.width/vw, r.height/vh), ox = (r.width-vw*s)/2, oy = (r.height-vh*s)/2;
      g.setAttribute('points', L.shown.map(p => (ox+p[0]*vw*s).toFixed(1)+','+(oy+p[1]*vh*s).toFixed(1)).join(' '));
    }
    ts = t; raf = requestAnimationFrame(glide);
  }
  C.draw = () => {
    const g = o.poly(), on = !!L.quad && !!C.stream, auto = o.auto(), done = auto && !L.armed;
    if (g) {
      g.style.display = on ? '' : 'none';
      if (on) { const k = Math.min(1, L.checks/LIVE.steady); g.setAttribute('class', done ? 'done' : ''); g.style.fill = done ? '' : `rgba(${o.color || '61,220,132'},${(0.12+0.33*k).toFixed(2)})`; g.style.strokeWidth = done ? '' : (3+3*k).toFixed(1); }
    }
    const h = !C.stream ? 'start' : !Eng.mode ? 'wait' : !on ? (L.lostAt && performance.now()-L.lostAt > 4000 ? 'lost' : 'point') : !auto ? 'tap' : L.same ? 'same' : done ? (C.one ? 'hold' : 'next') : L.empty ? 'blank' : 'hold';
    if (h !== hint) { hint = h; o.hint(h); }
  };
  C.rehint = () => { hint = ''; C.draw(); };
  C.snap = async () => {
    const v = o.video(); if (C.snapping || !C.stream || !C.open || !v || !v.videoWidth) return;
    C.snapping = true; const tk = token, d = o.scan(), one = C.one; let pg = null, added = false;
    try {
      const f = o.flash(); if (f) { f.classList.add('on'); setTimeout(() => f.classList.remove('on'), 60); }
      const k = Math.min(1, MAX_SRC/Math.max(v.videoWidth, v.videoHeight)), W = Math.round(v.videoWidth*k), H = Math.round(v.videoHeight*k);
      const seen = L.quad && performance.now()-L.seen < 500 ? L.quad.map(p => [p[0]*W, p[1]*H]) : null, mid = seen ? center(seen) : [W/2, H/2];
      if (!bigA) { bigA = document.createElement('canvas'); bigB = document.createElement('canvas'); }
      let best = -1;
      for (let n = 0; n < 3; n++) {                           // 3 quick pictures, keep the sharpest
        if (bigB.width !== W || bigB.height !== H) { bigB.width = W; bigB.height = H; }
        bigB.getContext('2d').drawImage(v, 0, 0, W, H);
        const s = sharpness(bigB, mid[0], mid[1]); if (s > best) { best = s; [bigA, bigB] = [bigB, bigA]; }
        if (n < 2) await sleep(35);
        if (tk !== token || d !== o.scan()) return;           // camera closed before the picture was taken
      }
      L.armed = false; L.gone = false; L.news = 0; L.same = false; L.empty = false; L.checks = 0; L.last = seen ? L.fp : null; L.fpWait = !seen;
      if (!one) {                                             // counted at once; the rest happens in the background
        const pv = document.createElement('canvas'), ps = 160/Math.max(W, H); pv.width = Math.round(W*ps); pv.height = Math.round(H*ps); pv.getContext('2d').drawImage(bigA, 0, 0, pv.width, pv.height);
        const img = pv.toDataURL('image/jpeg', 0.7); drop(pv); pg = o.snapped(img); added = true;
      }
      // exact corners from the full picture; when it disagrees with the outline you saw, the outline wins
      let q = null; if (Eng.mode) try { q = await find(bigA); } catch (e) {}
      if (seen) { if (q) { q = lineUp(q, seen); if (Math.max(...q.map((p, i) => dist(p, seen[i]))) > Math.hypot(W, H)*0.035) q = seen; } else q = seen; }
      // keep the page with a margin around it (the whole picture when no page was recognized)
      let x = 0, y = 0, w = W, h = H;
      if (seen) { const xs = q.map(p => p[0]), ys = q.map(p => p[1]), a = Math.min(...xs), b = Math.max(...xs), c = Math.min(...ys), e = Math.max(...ys), mx = (b-a)*0.15, my = (e-c)*0.15; x = Math.max(0, Math.floor(a-mx)); y = Math.max(0, Math.floor(c-my)); w = Math.min(W, Math.ceil(b+mx))-x; h = Math.min(H, Math.ceil(e+my))-y; }
      if (!q) q = defaultQuad(W, H, 0);
      const cut = document.createElement('canvas'); cut.width = w; cut.height = h; cut.getContext('2d').drawImage(bigA, -x, -y);
      const j = await safeJpeg(cut, 0.9); drop(cut); if (!j) throw new Error('memory');
      if (d !== o.scan()) return;                             // the scan was thrown away meanwhile
      const z = j.scale; added = false;
      o.ready(pg, {src: j.blob, quad: q.map(p => [(p[0]-x)*z, (p[1]-y)*z]), cam: {w: W*z, h: H*z, x: x*z, y: y*z}});
    } catch (e) { console.error(e); if (added) { added = false; o.failed(pg); } else o.failed(null); L.armed = true; L.last = null; }
    finally { C.snapping = false; if (!C.stream) freeBig(); if (C.open) C.draw(); }
  };
  return C;
}
// one share menu at a time; tells whether it was sent. null = sharing files isn't possible here
let sharing = false;
async function share(file, title) {
  if (sharing) return false;                                  // a second tap while the share menu is opening does nothing
  if (!(navigator.canShare && navigator.canShare({files: [file]}))) return null;
  sharing = true; try { await navigator.share(title ? {files: [file], title} : {files: [file]}); return true; } catch (e) { return false; } finally { sharing = false; }
}

root.Scan = {version: SCAN_VERSION, start, ready, find, render, makePdf, openPhoto, toCanvas, safeJpeg, drop, defaultQuad, newPage, dirty, clear, pager, camera, share,
  get mode() { return Eng.mode; }, set lib(v) { LIB = v; }, _eng: Eng, _live: LIVE, _ask: ask, _pixels: pixels};

})(self);
