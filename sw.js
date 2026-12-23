const V='naviga-21',BASE=['./','index.html','app.js','maplibre-gl.js','maplibre-gl.css','manifest.webmanifest','icon-192.png','icon-512.png','p/indice.json'];
self.addEventListener('install',e=>e.waitUntil(caches.open(V).then(c=>c.addAll(BASE)).then(()=>self.skipWaiting())));
self.addEventListener('activate',e=>e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(x=>x.startsWith('naviga-')&&x!==V&&x!=='naviga-mappa').map(x=>caches.delete(x)))).then(()=>self.clients.claim())));
let n=0;
async function mappa(r){const c=await caches.open('naviga-mappa'),h=await c.match(r);if(h)return h;
  const x=await fetch(r);if(x.ok){c.put(r,x.clone()).catch(()=>{});if(++n%200===0){const k=await c.keys();for(let i=0;i<k.length-3000;i++)c.delete(k[i]);}}return x;}
async function rete(r){const c=await caches.open(V);try{const x=await fetch(r);if(x.ok)c.put(r,x.clone()).catch(()=>{});return x;}catch(e){const h=await c.match(r,{ignoreSearch:true});if(h)return h;throw e;}}
self.addEventListener('fetch',e=>{if(e.request.method!=='GET')return;const u=new URL(e.request.url);
  if(u.hostname==='tiles.openfreemap.org')e.respondWith(mappa(e.request));
  else if(u.origin===location.origin&&u.href.startsWith(self.registration.scope))e.respondWith(rete(e.request));});
