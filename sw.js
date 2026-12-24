// Keeps Закупки working with no signal. Only the app's own files are kept here, never receipts or documents.
const VERSION = 'zakupky-v3', LIB = 'zakupky-lib-1';           // the big scanner library (13 MB) has its own box, so updates stay small
const TITLE = '<title>Закупки</title>', PAGE = './index.html', BIG = '/scanner/lib/opencv.js';
const CORE = [PAGE, './manifest.webmanifest', './config.json', './scan.js?v=1', './icon-180.png', './icon-512.png'];
// straight from the site, not a stale browser copy; a WiFi login page instead of the real file doesn't count
const fresh = async u => {
  const r = await fetch(new Request(u, {cache: 'reload'})), html = /html/.test(r.headers.get('content-type') || '');
  if (!r.ok || (html && u !== PAGE) || (u === PAGE && !(await r.clone().text()).includes(TITLE))) throw new Error(u + ' ' + r.status);
  return r;
};
self.addEventListener('install', e => {
  e.waitUntil((async () => {
    const c = await caches.open(VERSION);
    await Promise.all(CORE.map(async u => { await c.put(u, await fresh(u)); }));
    const l = await caches.open(LIB), had = await caches.match(BIG); if (had && !await l.match(BIG)) await l.put(BIG, had);   // the scanner library is kept after its first use
    await self.skipWaiting();
  })());
});
self.addEventListener('activate', e => {
  // other apps live on the same site: only touch this app's own boxes
  e.waitUntil(caches.keys().then(keys => Promise.all(keys.filter(k => k.indexOf('zakupky-') === 0 && k !== VERSION && k !== LIB).map(k => caches.delete(k))))
    .then(() => self.clients.claim()));
});
// the newest page when the internet is good; the saved one after 2.5 s of waiting, or when what arrives isn't our app (WiFi login page, error page)
async function page(req, e) {
  const c = await caches.open(VERSION), saved = await c.match(PAGE);
  const net = fetch(req.url, {cache: 'no-cache'}).then(async r => {
    if (!r.ok) return null;
    const copy = r.clone(); if (!(await r.text()).includes(TITLE)) return null;
    await c.put(PAGE, copy.clone()); return copy;
  }).catch(() => null);
  if (!saved) return await net || fetch(req);
  try { e.waitUntil(net); } catch (x) {}   // a slow new page still gets saved for next time
  return await Promise.race([net, new Promise(ok => setTimeout(() => ok(null), 2500))]) || saved.clone();
}
self.addEventListener('fetch', e => {
  const req = e.request, url = new URL(req.url), home = new URL('./', self.location).pathname, big = new URL(BIG, self.location).pathname;
  if (req.method !== 'GET' || url.origin !== location.origin) return;
  if (req.mode === 'navigate') { if (url.pathname === home || url.pathname === home + 'index.html') e.respondWith(page(req, e)); return; }
  if (url.pathname.endsWith('/config.json')) {   // settings: always the newest, the saved copy without signal
    e.respondWith(fetch(req).then(r => { if (r.ok && !/html/.test(r.headers.get('content-type') || '')) { const k = r.clone(); caches.open(VERSION).then(c => c.put('./config.json', k)); } return r; }).catch(() => caches.match('./config.json'))); return;
  }
  if (url.pathname !== big && (url.pathname.indexOf(home) !== 0 || !/\.(js|png|json|webmanifest)$/.test(url.pathname))) return;
  e.respondWith(caches.match(req).then(hit => hit || fetch(req).then(r => {
    if (r.ok && !/html/.test(r.headers.get('content-type') || '')) { const k = r.clone(); caches.open(url.pathname === big ? LIB : VERSION).then(x => x.put(req, k)); }
    return r;
  })));
});
