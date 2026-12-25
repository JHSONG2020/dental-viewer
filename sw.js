// OnDento: 인터넷이 없어도 화면이 열리게 뼈대 파일만 보관한다. 모델 자료(api)는 보관하지 않는다.
const NAME = 'dental-viewer-22', SHELL = ['./', 'index.html', 'manifest.json', 'icon.png', 'mount.js', 'articulator.dmv'];
self.addEventListener('install', e => { e.waitUntil(caches.open(NAME).then(c => c.addAll(SHELL)).catch(() => 0)); self.skipWaiting(); });
self.addEventListener('activate', e => { e.waitUntil(caches.keys().then(k => Promise.all(k.filter(x => x !== NAME && x !== 'shared').map(x => caches.delete(x))))); self.clients.claim(); });
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url);
  if (e.request.method === 'POST' && u.pathname.endsWith('/share')) {     // Android 공유: 받은 파일을 휴대폰 안 임시 칸에 두고 화면으로 넘긴다
    e.respondWith((async () => {
      const f = (await e.request.formData()).get('file');
      if (f) await (await caches.open('shared')).put('latest', new Response(f, { headers: { 'x-name': encodeURIComponent(f.name || 'shared.stl') } }));
      return Response.redirect('./?shared=1', 303);
    })());
    return;
  }
  if (e.request.method !== 'GET' || u.origin !== location.origin || u.pathname.includes('/api/')) return;
  e.respondWith(fetch(e.request).then(r => { const k = r.clone(); caches.open(NAME).then(c => c.put(e.request, k)); return r; })
    .catch(() => caches.match(e.request).then(r => r || caches.match('./'))));
});
