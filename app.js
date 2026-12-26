'use strict';
const $=i=>document.getElementById(i),Q=new URLSearchParams(location.search);
const OSV={height:3.5,width:2.5,length:6.8,weight:3.5},LENTO=1.1;
const VAL='https://valhalla1.openstreetmap.de/',FOTON='https://photon.komoot.io/api';
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const mem=(k,v)=>{try{if(v===undefined)return JSON.parse(localStorage.getItem('nav_'+k));localStorage.setItem('nav_'+k,JSON.stringify(v));}catch(e){return null;}};
const I=p=>`<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">${p}</svg>`;
const IC={f:I('<path d="M4 21V5a2 2 0 0 1 2-2h6a2 2 0 0 1 2 2v16M3 21h12M4 10h10M14 13h2a2 2 0 0 1 2 2v2a1.5 1.5 0 0 0 3 0V9l-3-3"/>'),d:I('<path d="M12 3s6 6.5 6 11a6 6 0 0 1-12 0c0-4.500 6-11 6-11z"/>'),
 p:I('<path d="M8 20V4h5a5 5 0 0 1 0 10H8"/>'),c:I('<path d="M3 17V7h12l1 4h3l2 3v3zM15 11h-3V7"/><circle cx="7" cy="18" r="1.800"/><circle cx="17" cy="18" r="1.800"/>'),m:I('<path d="M12 4l2.500 5 5.500.8-4 3.900 1 5.500-5-2.700-5 2.700 1-5.500-4-3.900 5.500-.8z"/>')};
IC.r=IC.p;
const VICINO=30000; // in guida: solo i punti entro 30 km
const NOMI={f:'Distributore',d:'Carico/scarico',p:'Parcheggio',c:'Area camper',r:'Area di sosta',m:'Posto salvato'},CORTI={f:'Gasolio',d:'Scarico',p:'Parcheggi',c:'Camper'};
let op=Object.assign({voce:true,noPedaggi:false,noAutostrade:false,salite:true,sterrate:false,tomtom:'',filtri:{f:1,d:1,p:1,c:1}},mem('op')||{}),posti=mem('posti')||[],rec=mem('recenti')||[];
const salvaOp=()=>mem('op',op);
let pos=null,meta=null,via=[],giro=null,guida=false,segui=true,tutti=false,indice=null,celle={},sim=null,wl=null;

// ---------- geometria ----------
const R=6371000,rad=Math.PI/180;
const dist=(a,b)=>{const x=(b[1]-a[1])*rad*Math.cos((a[0]+b[0])/2*rad),y=(b[0]-a[0])*rad;return R*Math.hypot(x,y);};
const rotta=(a,b)=>(Math.atan2((b[1]-a[1])*Math.cos(a[0]*rad),b[0]-a[0])/rad+360)%360;
const km=m=>m<950?Math.max(0,Math.round(m/50)*50)+' m':m<9950?(m/1000).toFixed(1).replace('.',',')+' km':Math.round(m/1000)+' km';
const ora=s=>new Date(Date.now()+s*1000).toLocaleTimeString('it-IT',{hour:'2-digit',minute:'2-digit'});
const durata=s=>{const m=Math.round(s/60);return m<60?m+' min':Math.floor(m/60)+' h '+String(m%60).padStart(2,'0');};
function decodifica(s){const o=[];let i=0,la=0,lo=0;const n=()=>{let r=0,h=0,b;do{b=s.charCodeAt(i++)-63;r|=(b&31)<<h;h+=5;}while(b>=32);return r&1?~(r>>1):r>>1;};while(i<s.length){la+=n();lo+=n();o.push([la/1e6,lo/1e6]);}return o;}
// proiezione del punto sul tratto i→i+1: distanza, metri percorsi, lato (+ destra)
function sulTratto(P,i,q){const a=P[i],b=P[i+1],k=Math.cos(a[0]*rad),bx=(b[1]-a[1])*k,by=b[0]-a[0],qx=(q[1]-a[1])*k,qy=q[0]-a[0],l=bx*bx+by*by;
 const t=l?Math.max(0,Math.min(1,(qx*bx+qy*by)/l)):0;return{d:Math.hypot(qx-t*bx,qy-t*by)*rad*R,t,lato:qx*by-qy*bx};}

// ---------- messaggi e voce ----------
let msgT;function msg(t,s=5){$('msg').textContent=t;$('msg').hidden=!t;clearTimeout(msgT);if(t&&s)msgT=setTimeout(()=>$('msg').hidden=true,s*1000);}
const ORD=['','prima','seconda','terza','quarta','quinta','sesta','settima','ottava','nona','decima'];
const leggibile=t=>t.replace(/\b([1-9])a uscita/g,(_,n)=>ORD[n]+' uscita').replace(/\bSP ?(\d+)/g,'provinciale $1').replace(/\bSS ?(\d+)/g,'statale $1').replace(/\bSR ?(\d+)/g,'regionale $1');
const vociIt=()=>window.speechSynthesis?speechSynthesis.getVoices().filter(v=>/^it/i.test(v.lang)):[];
const voceScelta=()=>{const l=vociIt();return l.find(v=>v.voiceURI===op.vociURI)||null;};
if(window.speechSynthesis)speechSynthesis.getVoices();
// Android abbassa o ferma musica e podcast solo se un'altra app "suona", e la sintesi vocale di Chrome da sola non lo chiede.
// Si fa partire un suono quasi muto sotto i 5 secondi (interruzione breve). Per restituire l'audio il suono deve FINIRE da solo:
// se viene solo messo in pausa, Chrome si tiene l'audio finche' l'app resta aperta.
let suoni=null,suonoUrl='',qualeS=0,parlaN=0,frase=null,guardia=0;const passi=[];
const passo=t=>{passi.push([performance.now(),t]);if(passi.length>12)passi.shift();const e=$('eas');if(e)e.textContent=passi.map((x,i)=>x[1]+(i?' (+'+((x[0]-passi[0][0])/1000).toFixed(1)+' s)':'')).join(' → ');};
function preparaSuoni(){if(suoni)return;const n=8000*4.5,b=new DataView(new ArrayBuffer(44+n*2)),w=(o,t)=>{for(let i=0;i<t.length;i++)b.setUint8(o+i,t.charCodeAt(i));};
 w(0,'RIFF');b.setUint32(4,36+n*2,true);w(8,'WAVEfmt ');b.setUint32(16,16,true);b.setUint16(20,1,true);b.setUint16(22,1,true);b.setUint32(24,8000,true);b.setUint32(28,16000,true);b.setUint16(32,2,true);b.setUint16(34,16,true);w(36,'data');b.setUint32(40,n*2,true);
 for(let i=0;i<n;i++)b.setInt16(44+i*2,Math.round(Math.sin(i/8000*2*Math.PI*40)*40),true);
 suonoUrl=URL.createObjectURL(new Blob([b],{type:'audio/wav'}));
 suoni=[0,1].map(()=>{const a=new Audio();a.preload='auto';a.addEventListener('ended',()=>{a.removeAttribute('src');a.load();if(!inSuono())passo('audio restituito');try{if(navigator.mediaSession)navigator.mediaSession.playbackState='none';}catch(e){}});return a;});}
const inSuono=()=>!!suoni&&suoni.some(a=>a.hasAttribute('src')&&!a.paused&&!a.ended);
async function suona(){preparaSuoni();qualeS=1-qualeS;const a=suoni[qualeS];a.src=suonoUrl;await new Promise(r=>{a.onloadedmetadata=r;setTimeout(r,700);a.load();});await Promise.race([a.play(),new Promise(r=>setTimeout(r,800))]);}
function lasciaAudio(){clearInterval(guardia);guardia=0;frase=null;if(!suoni)return;
 for(const a of suoni){if(!a.hasAttribute('src'))continue;try{a.currentTime=Math.max(0,a.duration-.08);if(a.paused)a.play().catch(()=>{});}catch(e){}
  setTimeout(()=>{if(!guardia&&a.hasAttribute('src')){a.pause();a.removeAttribute('src');a.load();passo('audio liberato a forza');}},1500);}}
async function parla(t){window.dettati=(window.dettati||[]).concat(t);if(!op.voce||!window.speechSynthesis)return;const n=++parlaN;
 try{clearInterval(guardia);guardia=0;
  if(op.abbassa!==false&&!inSuono())try{passi.length=0;await suona();passo('audio preso');await new Promise(r=>setTimeout(r,600));}catch(e){passo('audio non preso: '+e.name);}
  if(n!==parlaN)return;
  // la frase resta in una variabile globale: altrimenti Chrome puo' buttarla e non dire mai che e' finita
  const u=frase=new SpeechSynthesisUtterance(leggibile(t));u.lang='it-IT';u.volume=1;u.rate=op.lenta===false?1:.88;const v=voceScelta();if(v)u.voice=v;
  let partita=0,zitta=0;const t0=performance.now(),fine=c=>{if(n!==parlaN||frase!==u)return;passo('voce finita'+c);lasciaAudio();};
  u.onstart=()=>{partita=performance.now();};u.onend=()=>fine('');u.onerror=()=>fine(' (errore)');
  speechSynthesis.cancel();speechSynthesis.speak(u);passo('voce');
  guardia=setInterval(()=>{if(n!==parlaN)return;const ora=performance.now(),attiva=speechSynthesis.speaking||speechSynthesis.pending;
   zitta=attiva?0:zitta+1;if((zitta>=3&&ora-t0>1000)||ora-t0>4000+t.length*130){fine(' (controllo)');return;}
   const a=suoni&&suoni[qualeS];if(op.abbassa!==false&&a&&a.hasAttribute('src')&&a.duration-a.currentTime<1&&!a.cambio){a.cambio=true;suona().catch(()=>{}).finally(()=>{a.cambio=false;});}},200);
 }catch(e){lasciaAudio();}}
const metri=m=>m>=1000?(Math.round(m/100)/10).toString().replace('.',' virgola ')+(m<1050?' chilometro':' chilometri'):Math.round(m/50)*50+' metri';

// ---------- mappa ----------
// ---------- colori chiari o scuri: dopo il tramonto e in galleria ----------
function sole(g){const D=Math.PI/180,n=Date.now()/864e5+2440587.5-2451545,q=(280.46+.9856474*n)*D,h=(357.528+.9856003*n)*D,l=q+(1.915*Math.sin(h)+.02*Math.sin(2*h))*D,e=23.439*D,
 dec=Math.asin(Math.sin(e)*Math.sin(l)),ar=Math.atan2(Math.cos(e)*Math.sin(l),Math.cos(l)),o=((18.697375+24.0657098*n)%24*15+g[1])*D-ar;
 return Math.asin(Math.sin(g[0]*D)*Math.sin(dec)+Math.cos(g[0]*D)*Math.cos(dec)*Math.cos(o))/D;}
// in galleria il GPS si perde: la posizione si stima dalla velocita' con cui si e' entrati
function inGalleria(){const g=giro;if(!guida||!g||!g.gall||g.fuori>3||!pos)return false;const eta=sim?0:Math.max(0,(Date.now()-ultimoGps)/1000-1.5),x=g.s+Math.min(eta,240)*(pos.v||0);return g.gall.some(([a,b])=>x>a-40&&x<b-5);}
const buio=()=>op.tema==='scuro'||op.tema!=='chiaro'&&(inGalleria()||sole(pos?pos.g:[43.6,12.3])<-1);
const STILI={},urlStile=b=>'https://tiles.openfreemap.org/styles/'+(b?'dark':'liberty'),MIEI=['via','poi','altre','code','intorno'];let scuro=sole([43.6,12.3])<-1&&op.tema!=='chiaro'||op.tema==='scuro',scuroMappa=scuro;
// strade e scritte piu' leggibili della mappa scura originale
function ritocca(j){for(const l of j.layers){const P=l.paint=l.paint||{};if(l.id==='background')P['background-color']='#15171A';
  if(l.id==='water')P['fill-color']='#1B2C3F';if(l.id==='building'){P['fill-color']='#23262B';delete P['fill-outline-color'];}
  if(/^highway_(path|minor)$/.test(l.id))P['line-color']='#3D434B';if(/^highway_major_(inner|subtle)$/.test(l.id))P['line-color']='#5A626D';if(/^highway_motorway_(inner|subtle)$/.test(l.id))P['line-color']='#7A6A3E';if(/^highway_.*_casing$/.test(l.id))P['line-color']='#15171A';
  if(l.type==='symbol'&&/^(highway_name|place)/.test(l.id)){P['text-color']='#C9CDD3';P['text-halo-color']='#15171A';P['text-halo-width']=1.2;}}return j;}
async function stile(b){if(!STILI[b]){const j=await(await fetch(urlStile(b))).json();STILI[b]=b?ritocca(j):j;}return STILI[b];}
let cambioT=false;
async function tema(){const b=buio();if(b!==scuro||!tema.fatto){tema.fatto=true;scuro=b;document.documentElement.classList.toggle('scuro',b);document.querySelector('meta[name=theme-color]').content=b?'#0E3558':'#185FA5';}
 if(!map||!map.getSource('via')||scuroMappa===scuro||cambioT)return;cambioT=true;const v=scuro;
 try{const j=await stile(v);map.setStyle(j,{transformStyle:(p,n)=>({...n,sources:{...n.sources,...Object.fromEntries(MIEI.map(k=>[k,p.sources[k]]))},layers:[...n.layers,...p.layers.filter(l=>MIEI.includes(l.source))]})});scuroMappa=v;}catch(e){}finally{cambioT=false;}}
let map=null,mPos,mMeta,dita=0,pizzico=false,zoomMio=null,zoomK=-1,incrocio=false;
// vicino a una manovra la mappa si avvicina; resta vicina se subito dopo ce n'e' un'altra, poi torna com'era
function zoomGuida(v){const base=zoomMio??(v>22?15.2:16.6),g=giro;if(!guida||!g||g.fuori){incrocio=false;return base;}
 const m=g.M[g.k],p=g.M[g.k-1],d=m&&m.type!==8?m.s-g.s:1e9,A=g.aut[g.i],u=Math.max(v,6);
 incrocio=d<Math.max(120,u*(A?12:9))||!!p&&!p.salta&&p.type!==8&&g.s-p.s<30||incrocio&&d<Math.max(250,u*14);
 // piu' ci si avvicina piu' si ingrandisce; appena svoltato resta vicina per 30 m
 const q=!!p&&!p.salta&&p.type!==8&&g.s-p.s<30?0:d,vic=Math.max(0,Math.min(1,A?(400-q)/250:(160-q)/100));
 // se lo zoom e' stato cambiato a mano proprio a questo incrocio, comanda la mano
 return incrocio&&!(zoomMio!=null&&zoomK===g.k)?Math.max(base,A?16.2+.9*vic:17.3+vic):base;}
try{
 map=new maplibregl.Map({container:'map',style:urlStile(scuro),center:[12.3,43.6],zoom:6,attributionControl:{compact:true}});
 map.on('styleimagemissing',e=>{if(!map.hasImage(e.id))map.addImage(e.id,{width:1,height:1,data:new Uint8Array(4)});});
 map.on('load',()=>{
  map.addSource('via',{type:'geojson',data:vuoto()});map.addSource('poi',{type:'geojson',data:vuoto()});map.addSource('altre',{type:'geojson',data:vuoto()});map.addSource('code',{type:'geojson',data:vuoto()});map.addSource('intorno',{type:'geojson',data:vuoto()});
  map.addLayer({id:'altre',type:'line',source:'altre',paint:{'line-color':'#7C93AD','line-width':6},layout:{'line-cap':'round','line-join':'round'}});
  map.addLayer({id:'intorno',type:'line',source:'intorno',paint:{'line-color':'#E07B39','line-width':4,'line-opacity':.85},layout:{'line-cap':'round','line-join':'round'}});
  map.addLayer({id:'via0',type:'line',source:'via',paint:{'line-color':'#fff','line-width':11},layout:{'line-cap':'round','line-join':'round'}});
  map.addLayer({id:'via1',type:'line',source:'via',paint:{'line-color':'#2F80ED','line-width':7},layout:{'line-cap':'round','line-join':'round'}});
  map.addLayer({id:'code',type:'line',source:'code',paint:{'line-color':'#D62828','line-width':7},layout:{'line-cap':'round','line-join':'round'}});
  map.addLayer({id:'poi',type:'circle',source:'poi',paint:{'circle-radius':['interpolate',['linear'],['zoom'],8,2.5,11,5,14,10],'circle-stroke-width':['interpolate',['linear'],['zoom'],8,.5,12,2],'circle-stroke-color':'#fff','circle-color':['match',['get','t'],'f','#B4461F','d','#1B7FA8','c','#0F6E56','m','#7A3E9D','v','#111','#2B56B8']}});
  map.addLayer({id:'code0',type:'line',source:'code',paint:{'line-color':'#fff','line-width':13},layout:{'line-cap':'round','line-join':'round'}},'code');map.setPaintProperty('code','line-width',9);map.moveLayer('code0');map.moveLayer('code');
  map.on('click','poi',e=>{const p=giro&&giro.poi[e.features[0].properties.i];if(p)dettaglio(p);});
  disegna();if(scuro)scuroMappa=null;tema();stile(true).catch(()=>{});stile(false).catch(()=>{});
 });
 // un dito sposta la mappa (e smette di seguire); due dita o +/- cambiano lo zoom, che resta quello scelto
 const cv=map.getCanvasContainer(),conta=e=>{dita=e.touches.length;if(dita>1){pizzico=true;map.stop();}else if(!dita)setTimeout(()=>{if(!dita)pizzico=false;},250);};
 ['touchstart','touchend','touchcancel'].forEach(x=>cv.addEventListener(x,conta,{passive:true,capture:true}));
 map.on('dragstart',e=>{if(e.originalEvent&&!pizzico){segui=false;if(guida)$('centra').hidden=false;}});
 map.on('zoomend',e=>{if(e.originalEvent&&guida){zoomMio=map.getZoom();zoomK=giro?giro.k:-1;$('centra').hidden=false;}});
 let lt,l0;cv.addEventListener('touchstart',e=>{clearTimeout(lt);if(e.touches.length!==1||guida)return;const q=e.touches[0],r=cv.getBoundingClientRect();l0=[q.clientX,q.clientY];lt=setTimeout(()=>puntoLibero(map.unproject([l0[0]-r.left,l0[1]-r.top])),650);},{passive:true});
 cv.addEventListener('touchmove',e=>{const q=e.touches[0];if(l0&&(e.touches.length>1||Math.hypot(q.clientX-l0[0],q.clientY-l0[1])>8))clearTimeout(lt);},{passive:true,capture:true});['touchend','touchcancel'].forEach(x=>cv.addEventListener(x,()=>clearTimeout(lt),{passive:true}));
 map.on('contextmenu',e=>{if(!guida&&!matchMedia('(pointer:coarse)').matches)puntoLibero(e.lngLat);});
}catch(e){msg('La mappa non parte: '+e.message,0);}
if(map&&window.ResizeObserver)new ResizeObserver(()=>{map.resize();altoMappa=$('mw').clientHeight;}).observe($('mw'));
function vuoto(){return{type:'FeatureCollection',features:[]};}
function puntoLibero(l){dettaglio({t:'m',g:[l.lat,l.lng],n:'Punto sulla mappa',libero:true});}
const el=h=>{const d=document.createElement('div');d.innerHTML=h;return d.firstElementChild;};
// Osvaldo visto dall'alto: il muso e' in alto nel disegno, la mappa lo ruota verso la direzione di marcia
const OSVALDO=`<div class="osv"><svg viewBox="0 0 60 118"><g stroke="#04342C" stroke-width="2.500" stroke-linejoin="round"><path d="M9 24L3 21V29L9 31ZM51 24L57 21V29L51 31Z" fill="#1F1E1D"/><path d="M12 40V17Q13 5 22 3H38Q47 5 48 17V40Z" fill="#fff"/><path d="M14 25Q30 13 46 25L44 36H16Z" fill="#2A4A5E"/><rect x="7" y="29" width="46" height="80" rx="7" fill="#fff"/><path d="M12 109V115H48V109" fill="none"/></g><path d="M15 9L21 6.500M45 9L39 6.500" stroke="#F2C14E" stroke-width="4" stroke-linecap="round"/><path d="M11 39Q30 31 49 39" fill="none" stroke="#C0392B" stroke-width="4"/><path d="M11 39V104M49 39V104" stroke="#C0392B" stroke-width="2.500"/><rect x="17" y="47" width="26" height="25" rx="2" fill="#1D3E63"/><path d="M30 47V72M17 59.500H43" stroke="#6C93BC" stroke-width="1.200"/><rect x="22" y="80" width="16" height="14" rx="3" fill="#D8D6CE" stroke="#888" stroke-width="1.500"/></svg></div>`;
// Tra una posizione e l'altra il camper avanza alla sua velocita': un fotogramma alla volta, camper e mappa insieme
let vis=null,arrivo=null;
const giraVerso=(a,b,k)=>a+((b-a+540)%360-180)*k;
function mostraPos(p,dir){if(!map)return;
 if(!mPos)mPos=new maplibregl.Marker({element:el(OSVALDO),rotationAlignment:'map',pitchAlignment:'map',subpixelPositioning:true}).setLngLat([p[1],p[0]]).addTo(map);
 const g=giro&&guida&&!giro.fuori?giro:null;arrivo={p,dir,g,s:g?g.s:0,v:pos?pos.v:0,t:performance.now()};
 if(!guida||!vis){vis={p,dir:dir??0,g,s:arrivo.s,z:map.getZoom(),t:performance.now()};mPos.setLngLat([p[1],p[0]]);if(dir!=null)mPos.setRotation(dir);}}
function indiceDi(g,s,i){i=Math.min(i||0,g.P.length-2);while(i>0&&g.S[i]>s)i--;while(i<g.P.length-2&&g.S[i+1]<s)i++;return i;}
function fotogramma(ora){requestAnimationFrame(fotogramma);if(!guida||!arrivo||!vis||!map||document.hidden)return;
 const dt=Math.min(.1,Math.max(0,(ora-vis.t)/1000));vis.t=ora;const a=arrivo;
 if(a.g){const g=a.g;if(vis.g!==g){vis.g=g;vis.s=a.s;vis.i=0;}
  const meta=Math.min(g.tot,a.s+a.v*Math.min(2,(ora-a.t)/1000)),d=meta-vis.s;
  if(Math.abs(d)>250)vis.s=meta;else{const passo=a.v*dt+(d-a.v*dt)*(1-Math.exp(-dt/.7));vis.s+=d>-25?Math.max(0,passo):passo;} // piccoli errori: rallenta, non torna indietro
  vis.i=indiceDi(g,vis.s,vis.i);vis.p=avanti(g,vis.i,vis.s);
  if(g.tot-vis.s>3)vis.dir=giraVerso(vis.dir,rotta(vis.p,avanti(g,vis.i,vis.s+14)),1-Math.exp(-dt/.25));
 }else{vis.g=null;const k=1-Math.exp(-dt/.5);vis.p=[vis.p[0]+(a.p[0]-vis.p[0])*k,vis.p[1]+(a.p[1]-vis.p[1])*k];if(a.dir!=null)vis.dir=giraVerso(vis.dir,a.dir,k);}
 mPos.setLngLat([vis.p[1],vis.p[0]]);mPos.setRotation(vis.dir);
 if(segui&&!pizzico&&!dita){const z=zoomGuida(a.v),b=map.getBearing();
  vis.z=map.getZoom()+(z-map.getZoom())*(1-Math.exp(-dt/(zoomMio!=null&&!incrocio?.35:.8)));const pt=map.getPitch();
  map.jumpTo({center:[vis.p[1],vis.p[0]],bearing:giraVerso(b,vis.dir,1-Math.exp(-dt/.5)),zoom:vis.z,pitch:pt+(40-pt)*(1-Math.exp(-dt/.4)),padding:{top:altoMappa*.35,bottom:0,left:0,right:0}});}}
let altoMappa=600;requestAnimationFrame(fotogramma);
function disegna(){if(!map||!map.getSource('via'))return;
 map.getSource('via').setData(giro?{type:'Feature',geometry:{type:'LineString',coordinates:giro.P.map(a=>[a[1],a[0]])},properties:{}}:vuoto());
 const linea=P=>({type:'Feature',properties:{},geometry:{type:'LineString',coordinates:P.map(a=>[a[1],a[0]])}});
 map.getSource('altre').setData({type:'FeatureCollection',features:giro&&!guida?scelte.filter(g=>g!==giro).map(g=>linea(g.P)):[]});
 map.getSource('intorno').setData({type:'FeatureCollection',features:giro&&giro.intorno?giro.intorno.map(c=>({type:'Feature',properties:{},geometry:{type:'LineString',coordinates:c}})):[]});
 map.getSource('code').setData({type:'FeatureCollection',features:giro?giro.code.map(c=>linea(giro.P.filter((_,i)=>giro.S[i]>=c.s&&giro.S[i]<=c.f))).filter(f=>f.geometry.coordinates.length>1):[]});
 disegnaPoi();
 if(mMeta){mMeta.remove();mMeta=null;}
 if(meta){const w=document.createElement('div');w.innerHTML='<div class="pin" style="background:#C0392B;border:3px solid #fff"></div>';mMeta=new maplibregl.Marker({element:w,anchor:'bottom'}).setLngLat([meta.g[1],meta.g[0]]).addTo(map);}}
function disegnaPoi(){if(!map||!map.getSource('poi'))return;
 map.getSource('poi').setData({type:'FeatureCollection',features:giro?giro.poi.map((p,i)=>({p,i})).filter(o=>visibile(o.p)&&o.p.s>giro.s-100).map(({p,i})=>({type:'Feature',properties:{i,t:p.t},geometry:{type:'Point',coordinates:[p.g[1],p.g[0]]}})).concat(giro.velox.map(v=>({type:'Feature',properties:{i:-1,t:'v'},geometry:{type:'Point',coordinates:[v.g[1],v.g[0]]}}))):[]});}
function inquadra(){if(!map||!giro)return;const b=new maplibregl.LngLatBounds();giro.P.forEach(a=>b.extend([a[1],a[0]]));map.resize();map.fitBounds(b,{padding:{top:75,bottom:95,left:45,right:95},pitch:0,bearing:0,duration:600});}

// ---------- posizione ----------
let ultimoGps=0;
function gps(){if(!navigator.geolocation){msg('Questo browser non ha il GPS',0);return;}
 navigator.geolocation.watchPosition(g=>{if(!sim)nuovaPos([g.coords.latitude,g.coords.longitude],g.coords.speed||0,g.coords.heading,g.coords.accuracy);},
  e=>msg(e.code===1?'Serve il permesso per la posizione':inGalleria()?'In galleria: aspetto il GPS':'Segnale GPS assente'),{enableHighAccuracy:true,maximumAge:1000,timeout:20000});}
function nuovaPos(g,v,dir,acc){ultimoGps=Date.now();const prima=pos,grezza=dir!=null&&!isNaN(dir)&&v>=2?dir:null;
 if((dir==null||isNaN(dir)||v<1.5)&&pos)dir=pos.dir;if(isNaN(dir))dir=null;
 pos={g,v,dir,acc:acc||10,grezza};
 if(!prima&&!giro&&map)map.jumpTo({center:[g[1],g[0]],zoom:12});
 if(guida)avanza();else mostraPos(g,dir);}

// ---------- calcolo strada ----------
let calcolo=0,scelte=[];
async function valhalla(che,corpo){const r=await fetch(VAL+che,{method:'POST',body:JSON.stringify(corpo),signal:AbortSignal.timeout(30000)}),j=await r.json();
 if(!r.ok)throw new Error(j.error_code===442?'nessuna strada adatta alle misure di Osvaldo':(j.error||r.status));return j;}
const AUTO=()=>({...OSV,top_speed:100,use_tolls:op.noPedaggi?0:.5,use_highways:op.noAutostrade?0:1,use_tracks:0,exclude_unpaved:!op.sterrate});
const giusto=t=>t.replace(/\bsinstra\b/gi,'sinistra').replace(/\beentra\b/g,'entra').replace(/\bEentra\b/g,'Entra').replace(/(^|[\s.])ntra\b/g,'$1entra').replace(/\. poi ([A-ZÈ])/g,(_,c)=>', poi '+c.toLowerCase());
// testi delle manovre: "fare" si legge grande e si dice a voce (senza nomi di vie), "dove" si legge soltanto
const FARE={8:'prosegui dritto',9:'tieni la destra',10:'svolta a destra',11:'svolta stretto a destra',12:'fai inversione',13:'fai inversione',14:'svolta stretto a sinistra',15:'svolta a sinistra',16:'tieni la sinistra',17:'prendi lo svincolo dritto',18:'prendi lo svincolo a destra',19:'prendi lo svincolo a sinistra',20:'esci a destra',21:'esci a sinistra',22:'prosegui dritto',23:'tieni la destra',24:'tieni la sinistra',25:'immettiti sulla strada',28:'sali sul traghetto',29:'scendi dal traghetto',37:'immettiti a destra',38:'immettiti a sinistra'};
const maiu=t=>t.charAt(0).toUpperCase()+t.slice(1);
function dove(m){if(!m)return'';const g=m.sign||{},e=[...(g.exit_branch_elements||[]).slice(0,1),...(g.exit_toward_elements||[]).slice(0,2)].map(x=>x.text);
 return e.length?'verso '+e.join(', '):m.street_names&&m.street_names.length?'su '+m.street_names.slice(0,2).join(' / '):'';}
function frasi(M){M.forEach((m,k)=>{
 if(m.type===26){const u=M[k+1]&&M[k+1].type===27?M[k+1]:null,n=+m.roundabout_exit_count||0,o=ORD[n],giu=u&&m.bearing_before!=null&&u.bearing_after!=null&&Math.abs((u.bearing_after-m.bearing_before+540)%360-180)>150;
  m.dire='alla rotonda '+(giu?'torna indietro'+(o?', '+o+' uscita':''):o?'prendi la '+o+' uscita':'segui la strada');
  m.fare=(giu?'Torna indietro: ':'')+(n?n+'ª uscita':'rotonda');m.breve=giu?'torna indietro':m.fare;m.fare=maiu(m.fare);m.dove=dove(u)||dove(m);
  if(u){u.fare=m.fare;u.dove=m.dove;u.muta=true;u.roundabout_exit_count=n;}return;}
 if(m.type===27){if(!m.fare){m.fare='Esci dalla rotonda';m.dove=dove(m);m.muta=true;}return;}
 if(FARE[m.type]){m.dire=FARE[m.type];m.fare=maiu(m.dire);m.dove=dove(m);return;}
 m.dire=m.fare=m.type>=4&&m.type<=6&&!/^Tappa: /.test(m.instruction)?'arrivo'+(m.type===5?' sulla destra':m.type===6?' sulla sinistra':''):m.instruction;m.fare=maiu(m.fare);m.dove='';if(k<M.length-1&&(m.type===7||m.type<4))m.salta=true;});}
// la manovra che viene dopo la k e i metri che le separano (la rotonda conta dall'uscita)
function dopo(M,k){let u=k;if(M[k].type===26&&M[k+1]&&M[k+1].type===27)u=k+1;let j=u+1;while(j<M.length&&M[j].salta)j++;return M[j]?{m:M[j],d:M[j].s-M[u].s}:null;}
function costruisci(trip){const P=[],M=[],arrivi=[];
 trip.legs.forEach(l=>{const s=decodifica(l.shape),o=P.length?P.length-1:0;P.push(...(P.length?s.slice(1):s));l.maneuvers.forEach(m=>{for(const k in m)if(typeof m[k]==='string')m[k]=giusto(m[k]);});l.maneuvers.forEach(m=>M.push({...m,a:m.begin_shape_index+o,b:m.end_shape_index+o}));l.o=o;arrivi.push(P.length-1);});
 const S=[0];for(let i=1;i<P.length;i++)S[i]=S[i-1]+dist(P[i-1],P[i]);
 const aut=new Uint8Array(P.length);M.forEach(m=>{if(m.highway)aut.fill(1,m.a,m.b);});
 let t=0;M.forEach(m=>{m.s=S[m.a];m.t0=t;t+=m.time*LENTO;});
 const tArr=[];let nl=0;trip.legs.forEach((l,i)=>{nl+=l.maneuvers.length;tArr.push(nl<M.length?M[nl].t0:t);if(i<trip.legs.length-1){const u=M[nl-1],n='Tappa: '+((via[i]||{}).n||'');u.instruction=n;u.verbal_transition_alert_instruction=u.verbal_pre_transition_instruction=n;}});
 frasi(M);
 return{P,S,M,aut,legs:trip.legs.map(l=>({shape:l.shape,o:l.o})),lim:new Uint8Array(P.length),arrivi:arrivi.map(i=>S[i]),tArr,tot:S[S.length-1],tempo:t,ripida:null,picco:0,ripidi:[],code:[],ritardo:0,s:0,i:0,k:0,fuori:0,detto:{},poi:[],velox:[],pedaggio:trip.summary.has_toll};}
// limiti di velocita' e salite; in galleria e sui ponti la pendenza misura il monte, non la strada
// velocita' vera di un camper: il servizio conta tutte le statali a 47 km/h, anche dove il limite e' 90
const PASSO=[[90,80],[80,76],[70,68],[60,58],[50,47],[40,38],[30,29]],LIBERA={primary:[70,60,42],secondary:[62,50,36],tertiary:[50,42,30]};
function passo_(e){const L=e.speed_limit>0&&e.speed_limit<200?e.speed_limit:0,c=e.road_class,d=e.density||0,v=e.speed||40;
 if(e.use&&e.use!=='road')return v;
 if(c==='motorway')return Math.min(100,L||100); // Matteo: in autostrada 100, altrove i limiti (80 dove c'e' 90)
 if(c==='trunk')return L?Math.min(86,L*.95):Math.min(86,v);
 if(!LIBERA[c])return v;
 return L?(PASSO.find(x=>L>=x[0])||[0,22])[1]*(d>=6?.88:1):LIBERA[c][d<3?0:d<5?1:2];}
function mettiTempi(g,V){const T=[0];let k=0;for(let i=1;i<g.P.length;i++){while(k<g.M.length&&g.M[k].a<i){if(k)T[i-1]+=g.M[k].type===7||g.M[k].type===8?0:5;k++;}T[i]=T[i-1]+(g.S[i]-g.S[i-1])/((V[i-1]||40)/3.6);}
 g.T=T;g.tempo=T[T.length-1];g.M.forEach(m=>m.t0=T[m.a]);g.tArr=g.arrivi.map(x=>{let i=0;while(i<g.S.length-1&&g.S[i]<x-.5)i++;return T[i];});}
async function attributi(g){try{let r=0;const ga=[],V=new Float32Array(g.P.length);for(const l of g.legs){
  const j=await valhalla('trace_attributes',{encoded_polyline:l.shape,costing:'auto',costing_options:{auto:{...AUTO(),exclude_unpaved:false,use_tracks:.5}},shape_match:'edge_walk',filters:{action:'include',attributes:['edge.speed_limit','edge.speed','edge.road_class','edge.density','edge.use','edge.length','edge.weighted_grade','edge.tunnel','edge.bridge','edge.begin_shape_index','edge.end_shape_index']}});
  for(const e of j.edges){const a=e.begin_shape_index+l.o,b=e.end_shape_index+l.o;if(e.speed_limit>0&&e.speed_limit<200)g.lim.fill(e.speed_limit,a,Math.max(b,a+1));
   V.fill(passo_(e),a,Math.max(b,a+1));
   if(e.tunnel){const u=ga[ga.length-1];if(u&&g.S[a]-u[1]<100)u[1]=g.S[b];else ga.push([g.S[a],g.S[b]]);}
   const p=e.weighted_grade||0;if(!e.tunnel&&!e.bridge&&p>8){r+=e.length;if(e.length>.1&&p>g.picco)g.picco=p;if(p>=10&&e.length>.2)g.ripidi.push({p,l:e.length,g:g.P[Math.floor((a+b)/2)]});}}}
  mettiTempi(g,V);g.ripida=r;g.gall=ga.filter(([a,b])=>b-a>150);}catch(e){console.warn('attributi',e);}}
// peso di una strada: minuti, piu' 4 minuti per ogni km oltre l'8%
// una strada segnalata chiusa pesa un'ora nella scelta, ma non va scritta come traffico
const peso=g=>g.tempo/60+g.ritardo/60+(g.chiusa?60:0)+(op.salite?(g.ripida||0)*4:0);
async function calcola(ricalcolo){
 if(!pos){msg('Aspetto la posizione dal GPS…');return false;}
 const mio=++calcolo,punti=[{lat:pos.g[0],lon:pos.g[1]},...via.map(x=>({lat:x.g[0],lon:x.g[1]})),{lat:meta.g[0],lon:meta.g[1]}];
 if(pos.dir!=null&&pos.v>2){punti[0].heading=Math.round(pos.dir);punti[0].heading_tolerance=60;}
 const corpo={locations:punti,costing:'auto',costing_options:{auto:AUTO()},language:'it-IT',units:'kilometers',turn_lanes:true,...(via.length?{}:{alternates:2})};
 msg(ricalcolo?'Ricalcolo la strada…':'Cerco la strada per Osvaldo…',0);
 let L,sterr=false;try{let j;try{j=await valhalla('route',corpo);}catch(e){if(e instanceof TypeError||e.name==='TimeoutError')throw e;
   // si parte da (o si arriva a) una strada bianca: riprova permettendo le sterrate, le misure restano
   const p0={lat:punti[0].lat,lon:punti[0].lon};j=await valhalla('route',{...corpo,locations:[p0,...punti.slice(1)],costing_options:{auto:{...AUTO(),exclude_unpaved:false,use_tracks:.3}}});sterr=!op.sterrate;}
  L=[j.trip,...(j.alternates||[]).map(x=>x.trip)].map(costruisci);}
 catch(e){if(mio===calcolo)msg('Strada non calcolata: '+(e.name==='TimeoutError'||e instanceof TypeError?'manca la rete o il servizio non risponde':e.message),8);return false;}
 await Promise.all(L.map(attributi));if(mio!==calcolo)return false;
 if(op.salite&&!ricalcolo&&!via.length&&L[0].ripidi.length){try{ // prova a scansare i tratti peggiori
   const x=L[0].ripidi.sort((a,b)=>b.p*b.l-a.p*a.l).slice(0,4).map(r=>({lat:r.g[0],lon:r.g[1]}));
   const n=costruisci((await valhalla('route',{...corpo,alternates:0,exclude_locations:x})).trip);await attributi(n);
   if(n.ripida!=null&&n.ripida<L[0].ripida-.3&&n.tempo<L[0].tempo+2700&&!L.some(g=>Math.abs(g.tot-n.tot)<300))L.push(n);}catch(e){}}
 await Promise.all(L.map(g=>traffico(g,0,3e5)));if(mio!==calcolo)return false;
 L.sort((a,b)=>peso(a)-peso(b));scelte=L.filter((g,i)=>!i||g.tempo<L[0].tempo*1.6).slice(0,3);msg(sterr?'Attenzione: qui si può passare solo da una strada sterrata':'',8);usa(scelte[0]);return true;}
function usa(g){giro=g;disegna();aggiorna();
 if(!g.pronte){g.pronte=true;caricaPoi(g).then(()=>{if(giro===g){disegnaPoi();aggiorna();}}).catch(e=>{g.pronte=false;console.warn(e);msg('Soste non caricate: manca la rete?');});}}
const TASTI=[['noPedaggi','Pedaggi'],['noAutostrade','Autostrade']];
$('pref').onclick=async e=>{const b=e.target.closest('[data-o]');if(!b)return;const k=b.dataset.o;op[k]=!op[k];salvaOp();mostraScelte();if(meta&&await calcola())inquadra();};
function mostraScelte(){$('pref').hidden=guida||!giro;$('pref').innerHTML=TASTI.map(([k,n])=>`<button data-o="${k}" class="${op[k]?'':'on'}" aria-pressed="${!op[k]}">${n}: ${op[k]?'no':'sì'}</button>`).join('');
 const v=!guida&&giro&&scelte.length>1;$('alt').hidden=!v;if(!v)return;const rapida=Math.min(...scelte.map(g=>g.tempo+g.ritardo)),piana=Math.min(...scelte.map(g=>g.ripida??99));
 $('alt').innerHTML=scelte.map((g,i)=>`<button data-a="${i}" class="${g===giro?'on':''}"><b>${durata(g.tempo+g.ritardo)}</b> ${km(g.tot)}<br><span>${g.tempo+g.ritardo===rapida?'più veloce':g.ripida===piana?'meno salite':'alternativa'}</span></button>`).join('');}
$('alt').onclick=e=>{const b=e.target.closest('[data-a]');if(b){usa(scelte[b.dataset.a]);inquadra();}};
const salite=g=>g.ripida==null?'salite non verificate':g.ripida<.3?'nessuna salita ripida':'salite ripide '+g.ripida.toFixed(1).replace('.',',')+' km, fino al '+Math.round(g.picco)+'%';

// ---------- traffico (TomTom, chiave gratuita salvata solo sul telefono) ----------
const codeC={},TIPI={1:'Incidente',2:'Nebbia',3:'Pericolo',4:'Pioggia',5:'Ghiaccio',6:'Coda',7:'Corsia chiusa',8:'Strada chiusa',9:'Lavori',10:'Vento',11:'Allagamento',14:'Veicolo fermo'};
// quota gratuita TomTom: 2500 richieste al mese. Riquadri da 1 grado (limite 10.000 km2), copia valida 9 minuti, conteggio mensile
const NOMIT={accident:1,fog:2,dangerousConditions:3,rain:4,ice:5,jam:6,laneClosed:7,roadClosed:8,roadWorks:9,wind:10,flooding:11,brokenDownVehicle:14};
function contaT(n){const m=new Date().toISOString().slice(0,7);let c=mem('quota');if(!c||c.m!==m)c={m,n:0};c.n+=n;if(n)mem('quota',c);return c.n;}
// perche' TomTom rifiuta: prova la stessa chiave sulla mappa, che ogni chiave valida puo' leggere
async function diagnosiT(){const k=op.tomtom,c=encodeURIComponent(k),st=[];
 if(/[^A-Za-z0-9_-]/.test(k))return'La chiave contiene spazi, puntini o simboli: è copiata a metà. Su my.tomtom.com/keys tocca la chiave per copiarla intera.';
 for(const u of['https://api.tomtom.com/maps/orbis/display/raster/tile/0/0/0?apiVersion=2&style=street-light&key='+c,'https://api.tomtom.com/map/1/tile/basic/main/0/0/0.png?key='+c])try{st.push((await fetch(u,{signal:AbortSignal.timeout(15000)})).status);}catch(e){st.push(0);}
 const cod=` (caratteri: ${k.length}, codici: ${[...ultT,'-',...st].join(' ')})`;
 if(st.includes(200))return'La chiave è giusta, ma non ha il servizio traffico. Su my.tomtom.com/keys apri i tre puntini accanto alla chiave, attiva i prodotti Traffic e salva.'+cod;
 if(st.every(x=>x===401)&&ultT.every(x=>x===401))return'TomTom non riconosce questa chiave: ricopiala intera toccandola su my.tomtom.com/keys.'+cod;
 return'TomTom rifiuta la chiave: può essere limitata a un altro sito, oppure appena creata e non ancora attiva.'+cod;}
let ultT=[],chiaveNuova=false;
async function chiediT(b){ultT=[];if(/[^A-Za-z0-9_-]/.test(op.tomtom))throw new Error('chiave TomTom non accettata');const get=async(u,h)=>{if(contaT(0)>=2400)throw new Error('quota gratuita del mese quasi finita: traffico in pausa');contaT(1);const r=await fetch(u,{headers:h,signal:AbortSignal.timeout(15000)});ultT.push(r.status);return r;};
 const k=encodeURIComponent(op.tomtom);let r=null;
 if(op.ttNuovo!==true){r=await get(`https://api.tomtom.com/traffic/services/5/incidentDetails?key=${k}&bbox=${b}&fields=${encodeURIComponent('{incidents{type,geometry{type,coordinates},properties{iconCategory,delay,from,to,startTime,endTime,lastReportTime,probabilityOfOccurrence,events{description}}}}')}&language=it-IT&timeValidityFilter=present`);}
 if(!r||r.status===401||r.status===403){const r2=await get(`https://api.tomtom.com/maps/orbis/traffic/incidents/details?apiVersion=2&bbox=${b}&timeValidity=present`,{'TomTom-Api-Key':op.tomtom,Attributes:'incidents(type,geometry(type,coordinates),properties(iconCategory,delayInSeconds,from,to,startTime,endTime,lastReportTime,probabilityOfOccurrence,events(description)))','Accept-Language':'it-IT'});if(r2.ok)op.ttNuovo=true;if(r2.ok||!r)r=r2;}
 if(!r.ok)throw new Error(r.status===403||r.status===401?'chiave TomTom non accettata':r.status===429?'quota TomTom finita':'TomTom: errore '+r.status);
 return((await r.json()).incidents||[]).map(x=>{const p=x.properties||{};return{geometry:x.geometry,properties:{iconCategory:NOMIT[p.iconCategory]||+p.iconCategory||0,delay:p.delayInSeconds??p.delay??0,da:p.from,a:p.to,inizio:p.startTime,fine:p.endTime,visto:p.lastReportTime,prob:p.probabilityOfOccurrence,che:(p.events||[]).map(e=>e.description).filter(Boolean).join(', ')}};});}
const inCorso={};
async function cellaTraffico(k){const c=codeC[k];if(c&&Date.now()-c.t<540000)return c.v;if(inCorso[k])return inCorso[k];const[y,x]=k.split('_').map(Number);
 return inCorso[k]=chiediT(`${x},${y},${x+1},${y+1}`).then(v=>{codeC[k]={t:Date.now(),v};return v;}).finally(()=>delete inCorso[k]);}
let trafErr='';
async function traffico(g,da,a){if(!op.tomtom)return;try{
 const ks=new Set(),B=new Map();for(let i=0;i<g.P.length;i++){if(g.S[i]<da-500||g.S[i]>a)continue;ks.add(Math.floor(g.P[i][0])+'_'+Math.floor(g.P[i][1]));}
 const vie=[];for(let i=0;i<g.P.length-1;i++){const n=Math.max(1,Math.ceil((g.S[i+1]-g.S[i])/150));for(let j=0;j<n;j++){const la=g.P[i][0]+(g.P[i+1][0]-g.P[i][0])*j/n,lo=g.P[i][1]+(g.P[i+1][1]-g.P[i][1])*j/n,k=Math.floor(la*500)*100000+Math.floor(lo*500);let b=B.get(k);if(!b)B.set(k,b=[]);if(b[b.length-1]!==i)b.push(i);}}
 const sulla=c=>{const q=[c[1],c[0]],cy=Math.floor(q[0]*500),cx=Math.floor(q[1]*500);let m=null;for(let y=-1;y<2;y++)for(let x=-1;x<2;x++)for(const i of B.get((cy+y)*100000+cx+x)||[]){const z=sulTratto(g.P,i,q);if(!m||z.d<m.d)m={d:z.d,s:g.S[i]+z.t*(g.S[i+1]-g.S[i])};}return m&&m.d<30?m.s:null;};
 const visti=new Set(),tutte=[];(await Promise.all([...ks].map(cellaTraffico))).flat().forEach(x=>{const p=x.properties||{},c=x.geometry&&x.geometry.type==='LineString'?x.geometry.coordinates:null;if(!c||c.length<2)return;
  const h=c[0]+'|'+c.length+'|'+p.iconCategory;if(visti.has(h))return;visti.add(h);
  const grave=p.delay>60||[1,8].includes(p.iconCategory);if(!grave||/^(risk_of|improbable)$/.test(p.prob||''))return;tutte.push(c);
  // tratto piu' lungo della coda che sta sulla mia strada e nel mio verso; il ritardo conta in proporzione
  const q=c.map(z=>[z[1],z[0]]),v=c.map(sulla);let tot=0,run=null,best=null;
  for(let i=1;i<c.length;i++){const l=dist(q[i-1],q[i]);tot+=l;const a=v[i-1],b=v[i],su=a!=null&&b!=null&&b>=a-5&&Math.abs(b-a-l)<Math.max(25,l*.35);
   if(su){if(!run)run={s:a,f:b,l:0};run.f=b;run.l+=l;if(!best||run.l>best.l)best=run;}else if(l>15)run=null;}
  if(!best||best.l<Math.min(120,tot*.6))return;
  if(p.iconCategory===8&&best.l<Math.min(300,tot*.8))return; // rampa o strada laterale chiusa, non la mia
  vie.push({p,s:best.s,f:best.f,rit:Math.round((p.delay||0)*Math.min(1,best.l/tot)),tipo:TIPI[p.iconCategory]||'Rallentamento',chiusa:p.iconCategory===8});});
 // se nello stesso tratto c'e' una coda che si muove, la strada non e' chiusa del tutto; una chiusura vecchia di mesi puo' essere rimasta per errore
 for(const c of vie)if(c.chiusa){const n=c.p.visto||c.p.inizio,vecchia=n&&Date.now()-Date.parse(n)>30*864e5;if(vecchia||vie.some(x=>!x.chiusa&&x.rit>0&&Math.min(x.f,c.f)-Math.max(x.s,c.s)>(c.f-c.s)*.5)){c.chiusa=false;c.dubbia=true;}c.tipo=c.dubbia?'Forse chiusa':'Segnalata chiusa';}
 vie.sort((a,b)=>a.s-b.s);g.code=vie;g.intorno=tutte;g.ritardo=ritResta(g);g.chiusa=vie.some(c=>c.chiusa&&c.f>g.s);g.traf=Date.now();trafErr='';
 }catch(e){trafErr=e instanceof TypeError||e.name==='TimeoutError'?'traffico non raggiungibile':e.message;}}
let ultTraf=0,proposta=0;
const quando=t=>{const d=new Date(t);return isNaN(d)?'':d.toLocaleDateString('it-IT',{day:'numeric',month:'long',...(d.getFullYear()!==new Date().getFullYear()?{year:'numeric'}:{})})+' alle '+d.toLocaleTimeString('it-IT',{hour:'2-digit',minute:'2-digit'});};
function dettCoda(c){const p=c.p||{};return[p.che&&esc(p.che),(p.da||p.a)&&'Tra '+esc(p.da||'?')+' e '+esc(p.a||'?'),p.inizio&&'Dal '+quando(p.inizio),p.fine&&'Fino al '+quando(p.fine),p.visto&&'Ultima conferma: '+quando(p.visto),'Segnalazione di TomTom: può essere sbagliata, comandano i cartelli.'].filter(Boolean).join('<br>');}
$('avvisi').onclick=e=>{const b=e.target.closest('[data-c]'),c=b&&giro&&giro.code[b.dataset.c];if(!c)return;foglio(`<h2>${c.tipo}</h2><p>${dettCoda(c)}</p><button class="btn" id="chi" style="width:100%;margin-top:12px">Chiudi</button>`);$('chi').onclick=chiudi;};
async function controllaTraffico(){if(!guida||!op.tomtom||!giro||Date.now()-ultTraf<600000)return;ultTraf=Date.now();const g=giro,prima=g.ritardo;await traffico(g,g.s,g.s+80000);if(giro!==g||!guida)return;disegna();aggiorna();
 const ch=g.code.find(c=>c.chiusa&&c.f>g.s);
 if((g.ritardo<600&&!ch)||via.length||Date.now()-proposta<900000)return;
 try{const j=await valhalla('route',{locations:[{lat:pos.g[0],lon:pos.g[1],...(pos.dir!=null?{heading:Math.round(pos.dir),heading_tolerance:60}:{})},{lat:meta.g[0],lon:meta.g[1]}],costing:'auto',costing_options:{auto:AUTO()},language:'it-IT',units:'kilometers',turn_lanes:true,alternates:2,...(ch?{exclude_locations:Array.from({length:Math.min(20,Math.ceil((ch.f-ch.s)/150)+1)},(_,j,n=Math.min(20,Math.ceil((ch.f-ch.s)/150)+1))=>ch.s+(ch.f-ch.s)*(j+.5)/n).map(s=>{let i=0;while(i<g.S.length-2&&g.S[i+1]<s)i++;const q=avanti(g,i,s);return{lat:q[0],lon:q[1]};})}:{})});
  const L=[j.trip,...(j.alternates||[]).map(x=>x.trip)].map(costruisci);await Promise.all(L.map(x=>attributi(x).then(()=>traffico(x,0,80000))));L.sort((a,b)=>peso(a)-peso(b));
  const resta=tempoResta(g)+ritResta(g),n=L[0],gua=resta-n.tempo-n.ritardo;if(giro!==g||!guida||(ch?n.chiusa:gua<300))return;proposta=Date.now();const diff=Math.round(-gua/60);
  if(ch){parla('Più avanti la strada è segnalata chiusa. C\'è un\'alternativa');foglio(`<h2>Strada segnalata chiusa</h2><p>${dettCoda(ch)}</p><p>Alternativa: ${km(n.tot)} · ${diff>0?diff+' min in più':'stesso tempo o meno'} · ${salite(n)}</p><div class="g"><button class="btn" id="si">Cambia strada</button><button class="btn sec" id="chi">Resta qui</button></div>`);$('chi').onclick=chiudi;$('si').onclick=()=>{chiudi();if(guida&&giro===g)usa(n);};return;}
  parla('Traffico più avanti. C\'è una strada alternativa che fa risparmiare '+Math.round(gua/60)+' minuti');
  foglio(`<h2>Traffico: +${Math.round(g.ritardo/60)} min</h2><p>Strada alternativa: risparmi circa ${Math.round(gua/60)} min · ${km(n.tot)} · ${salite(n)}</p><div class="g"><button class="btn" id="si">Cambia strada</button><button class="btn sec" id="chi">Resta qui</button></div>`);
  $('chi').onclick=chiudi;$('si').onclick=()=>{chiudi();if(guida&&giro===g)usa(n);};}catch(e){console.warn(e);}}
const ritResta=g=>g.code.filter(c=>c.f>g.s).reduce((t,c)=>t+c.rit,0);
function tempoResta(g){if(g.T){const i=Math.min(g.i,g.T.length-2),l=g.S[i+1]-g.S[i];return Math.max(0,g.tempo-g.T[i]-(l>0?Math.max(0,Math.min(1,(g.s-g.S[i])/l)):0)*(g.T[i+1]-g.T[i]));}
 let c=g.M.findIndex(m=>m.s>g.s);c=c<0?g.M.length-1:Math.max(0,c-1);const M=g.M[c],l=g.S[M.b]-M.s;return Math.max(0,g.tempo-M.t0-(l>0?(g.s-M.s)/l*M.time*LENTO:0));}

// ---------- soste lungo la strada ----------
async function cella(k){if(celle[k])return celle[k];const r=await fetch('p/'+k+'.json');if(!r.ok)throw new Error(k);return celle[k]=await r.json();}
const LARGO={f:400,d:5000,p:400,c:5000,r:250,m:5000,v:30};
async function caricaPoi(g){
 if(!indice)indice=await(await fetch('p/indice.json')).json();
 const ci=new Set(indice.celle),serve=new Set(),B=new Map(),PS=.02;
 for(let i=0;i<g.P.length-1;i++){const n=Math.max(1,Math.ceil((g.S[i+1]-g.S[i])/700));
  for(let j=0;j<=n;j++){const la=g.P[i][0]+(g.P[i+1][0]-g.P[i][0])*j/n,lo=g.P[i][1]+(g.P[i+1][1]-g.P[i][1])*j/n;
   const k=Math.floor(la/PS)*10000+Math.floor(lo/PS);let b=B.get(k);if(!b)B.set(k,b=[]);if(b[b.length-1]!==i)b.push(i);
   for(const x of[-.06,.06])for(const y of[-.06,.06]){const c=Math.floor((la+x)*2)+'_'+Math.floor((lo+y)*2);if(ci.has(c))serve.add(c);}}}
 const dati=[];let perse=0;await Promise.all([...serve].map(k=>cella(k).then(v=>dati.push(...v)).catch(()=>perse++)));if(perse)msg('Una parte delle soste non è stata caricata');
 const grezzi=dati.concat(posti.map(x=>['m',x.g[0],x.g[1],x.n])),ris=[];
 for(const x of grezzi){const t=x[0],q=[x[1],x[2]],l=LARGO[t],nr=l>1000?3:1,cy=Math.floor(q[0]/PS),cx=Math.floor(q[1]/PS);let m=null;
  for(let a=-nr;a<=nr;a++)for(let b=-nr;b<=nr;b++)for(const i of B.get((cy+a)*10000+cx+b)||[]){const z=sulTratto(g.P,i,q);if(!m||z.d<m.d){m=z;m.i=i;}}
  if(!m||m.d>l)continue;
  const A=g.aut[m.i],dx=m.lato>0;
  if(A&&(t==='p'||(t==='f'&&!x[6])))continue;         // dall'autostrada non ci si arriva
  if(!A&&t==='f'&&x[6])continue;
  if((t==='r'||(A&&t==='f'))&&!dx)continue;            // area di servizio dell'altra carreggiata
  const p={t,g:q,n:x[3],s:g.S[m.i]+m.t*(g.S[m.i+1]-g.S[m.i]),d:m.d,dx,aut:!!A};
  if(t==='v'){if(!A||dx||m.d<15)g.velox.push({s:p.s,g:q,lim:x[4]});continue;}
  if(t==='f'){p.self=x[4];p.serv=x[5];p.min=Math.min(x[4]||9,x[5]||9);p.q=x[7];}else if(t!=='m'){p.h=x[4];p.pag=x[5];p.sca=t!=='p'&&x[6];p.cam=t==='p'&&x[6];}
  ris.push(p);}
 ris.sort((a,b)=>a.s-b.s);g.poi=ris;g.velox.sort((a,b)=>a.s-b.s);g.velox=g.velox.filter((v,i,L)=>!i||v.s-L[i-1].s>60);}
// deviazione vera: km in piu' per entrare e tornare sul percorso (conta sensi unici, spartitraffico e misure)
async function deviazione(g,p){if(p.dev!==undefined)return;p.dev=null;const sa=Math.max(0,p.s-3000),sb=Math.min(g.tot,p.s+3000),in_=s=>{let i=0,j=g.S.length-1;while(i<j-1){const m=(i+j)>>1;if(g.S[m]<=s)i=m;else j=m;}return avanti(g,i,s);},L=a=>({lat:a[0],lon:a[1]});
 try{const j=await valhalla('sources_to_targets',{sources:[L(in_(sa)),L(p.g)],targets:[L(p.g),L(in_(sb))],costing:'auto',costing_options:{auto:{...AUTO(),exclude_unpaved:false,use_tracks:.3}},units:'kilometers'});
  const m=j.sources_to_targets,x=m[0][0].distance,y=m[1][1].distance;if(x==null||y==null){p.dev=99000;return;}
  p.dev=Math.max(0,Math.round((x+y)*1000-(sb-sa)));p.sv=sa+x*1000;}catch(e){if(e instanceof TypeError||e.name==='TimeoutError')p.dev=undefined;}}
const comodo=(p,max)=>p.dev!=null?p.dev<=max:p.d<=60;
const vicinanza=p=>Math.max(0,(p.sv??p.s)-giro.s);
let calcolaDev=false;
async function deviazioni(){const g=giro;if(calcolaDev||!g||!g.poi.length)return;calcolaDev=true;try{
 const av=g.poi.filter(p=>p.s>g.s+30&&p.t!=='m'),c=[];
 // per ogni tipo va avanti finche' ne trova uno comodo, entro 40 km
 for(const[t,n,max]of[['f',4,400],['d',2,10000],['c',2,10000],['p',5,800],['r',1,800]]){let k=0;for(const p of av){if(p.t!==t)continue;if(p.s>g.s+VICINO)break;if(p.dev!=null){if(p.dev<=max)break;continue;}if(p.dev===undefined){c.push(p);if(++k>=n)break;}}}
 c.push(...av.filter(p=>p.t==='f'&&p.s<g.s+VICINO).sort((a,b)=>a.min-b.min).slice(0,4));
 let n=0;for(const p of new Set(c)){if(p.dev!==undefined)continue;await deviazione(g,p);n++;if(giro!==g||n>=6)break;}
 if(n&&giro===g){ultLista=0;aggiorna();}}finally{calcolaDev=false;}}
setInterval(()=>{if(giro&&!document.hidden)deviazioni();},4000);
const visibile=p=>p.t==='m'||(p.t==='d'?op.filtri.d:p.t==='r'?op.filtri.p:op.filtri[p.t]||(p.sca&&op.filtri.d));
const titolo=p=>p.n||(p.cam?'Parcheggio per camper':NOMI[p.t]);
function sotto(p){const a=[];if(p.t==='f')a.push(p.self&&p.self<=(p.serv||9)?'self':'servito');else if(p.n)a.push(NOMI[p.t]);
 if(p.sca&&p.t!=='d')a.push('con scarico');
 if(p.dev>=90000)a.push('non raggiungibile');else if(p.dev>150)a.push('allunghi '+km(p.dev));else if(p.d>60&&p.dev==null)a.push('a '+km(p.d)+' dalla strada');else if(!p.aut&&p.t!=='m')a.push(p.dx?'a destra':'a sinistra');
 if(p.aut&&p.d>300)a.push('serve uscire');
 if(p.t==='p')a.push(p.h?'altezza '+String(p.h).replace('.',',')+' m':'altezza non verificata');return a.join(' · ');}
const prezzo=p=>{const x=p.min??(p.self||p.serv);return x?x.toFixed(3).replace('.',',')+' €':'';};
const riga=(p,i,eco)=>`<button class="r" data-i="${i}"><span class="b ${p.t}">${IC[p.t]}</span><span class="x"><span class="n" style="display:block">${esc(titolo(p))}</span><span class="s" style="display:block">${esc((eco?'il più economico · ':'')+sotto(p))}</span></span><span class="k">${km(vicinanza(p))}${p.t==='f'?`<small>${prezzo(p)}</small>`:''}</span></button>`;
let elenco2=false;
function aggiornaLista(){const g=giro,av=g.poi.map((p,i)=>({p,i})).filter(o=>o.p.s>g.s+30&&visibile(o.p)&&(!guida||o.p.s<g.s+VICINO));
 const fu=av.filter(o=>o.p.t==='f'&&o.p.s<g.s+VICINO&&comodo(o.p,1500));const eco=fu.length>1?fu.reduce((a,b)=>b.p.min<a.p.min?b:a).i:-1;
 let l;if(tutti||(guida&&elenco2))l=av.slice(0,80);else{const v={};// per gasolio e parcheggi solo quelli davvero sulla strada; aree camper e scarichi anche fuori, con la deviazione scritta
  l=av.filter(o=>{const c=o.p.t==='r'?'p':o.p.t;if(v[c]||o.p.dev>10000)return false;if((c==='f'&&!comodo(o.p,400))||(c==='p'&&(!comodo(o.p,800)))) return false;return v[c]=1;});
  const e=av.find(o=>o.i===eco);if(e&&!l.includes(e)&&op.filtri.f){l.push(e);l.sort((a,b)=>a.p.s-b.p.s);}}
 const f1=l.find(o=>o.i===eco)||l.find(o=>o.p.t==='f'),pochi=l.filter(o=>o.p.t==='f'?o===f1:vicinanza(o.p)<10000&&(o.p.dev!=null?o.p.dev<=1500:o.p.d<=150)).slice(0,3);if(f1&&!pochi.includes(f1))pochi[2]=f1;
 $('mini').innerHTML=guida&&!elenco2?pochi.map(o=>`<button class="mi" data-i="${o.i}" aria-label="${esc(titolo(o.p))}"><span class="b ${o.p.t}">${IC[o.p.t]}</span><span><b>${km(vicinanza(o.p))}</b>${o.p.t==='f'?`<small class="${o.i===eco?'eco':''}">${prezzo(o.p)}</small>`:''}${o.p.dev>150?`<small class="dv">allunghi ${km(o.p.dev)}</small>`:o.p.dev==null&&o.p.d>300?`<small class="dv">a ${km(o.p.d)} di lato</small>`:''}</span></button>`).join(''):'';
 const L=$('lista'),y=L.scrollTop;L.className=tutti?'tutti':guida?'':'corta';
 L.innerHTML=l.length?l.map(o=>riga(o.p,o.i,o.i===eco)).join(''):`<div class="tit" style="padding-bottom:14px">${guida?'Niente nei prossimi 30 km':'Nessuna sosta con questi filtri'}</div>`;L.scrollTop=y;}
$('mini').onclick=$('lista').onclick=e=>{const b=e.target.closest('[data-i]');if(b)dettaglio(giro.poi[b.dataset.i]);};
function filtri(){$('filtri').innerHTML=['f','d','p','c'].map(t=>`<button class="${t} ${op.filtri[t]?'on':''}" data-f="${t}" aria-pressed="${!!op.filtri[t]}">${IC[t]}${CORTI[t]}</button>`).join('')+(guida?'':`<button data-f="tutti">${tutti?'Meno':'Tutti'}</button>`);}
$('filtri').onclick=e=>{const b=e.target.closest('[data-f]');if(!b)return;if(b.dataset.f==='tutti')tutti=!tutti;else{op.filtri[b.dataset.f]=op.filtri[b.dataset.f]?0:1;salvaOp();}filtri();aggiornaLista();disegnaPoi();};

// ---------- guida ----------
const ANG={9:45,10:90,11:135,12:180,13:180,14:-135,15:-90,16:-45,18:45,19:-45,20:45,21:-45,23:30,24:-30,37:30,38:-30};
function freccia(m){if(m.type===26||m.type===27)return`<svg viewBox="0 0 54 54"><circle cx="27" cy="27" r="19" fill="none" stroke="#fff" stroke-width="5" stroke-dasharray="95 25"/><text x="27" y="35" text-anchor="middle" fill="#fff" font-size="22" font-weight="700">${+m.roundabout_exit_count||''}</text></svg>`;
 if(m.type>=4&&m.type<=6)return'<svg viewBox="0 0 54 54"><path d="M14 48V8h27l-6 9 6 9H14" fill="none" stroke="#fff" stroke-width="5" stroke-linejoin="round"/></svg>';
 return`<svg viewBox="0 0 54 54"><path transform="rotate(${ANG[m.type]||0} 27 27)" d="M27 48V10M12 25L27 9l15 16" fill="none" stroke="#fff" stroke-width="6" stroke-linecap="round" stroke-linejoin="round"/></svg>`;}
function passate(g){while(via.length&&g.arrivi.length>1&&((g.s>g.arrivi[0]-60&&dist(pos.g,via[0].g)<250)||dist(pos.g,via[0].g)<80||g.s>g.arrivi[0]+300)){const n=via.shift().n,sa=g.arrivi.shift();g.M.forEach((m,k)=>{if(/^Tappa: /.test(m.instruction)&&Math.abs(m.s-sa)<5)g.detto[k+'v']=g.detto[k+'l']=1;});g.tArr.shift();msg('Tappa raggiunta: '+n,8);parla('Tappa raggiunta. Quando vuoi, si continua');salvaViaggio();if(elenco2)mostraTappe();}}
const salvaViaggio=()=>mem('viaggio',meta?{meta,via}:null);
// una tappa nuova va al suo posto lungo la strada; se e' lontana dal percorso, dove allunga meno
function aggiungi(x){const T=[pos?{g:pos.g}:via[0]||meta,...via,meta];let b=via.length,c=1e12;for(let i=0;i<=via.length;i++){const d=dist(T[i].g,x.g)+dist(x.g,T[i+1].g)-dist(T[i].g,T[i+1].g);if(d<c){c=d;b=i;}}via.splice(b,0,{n:x.n,s:x.s,g:x.g});}
let occupato=false;
async function cambiaTappe(f){if(occupato){msg('Un attimo, sto ancora calcolando…');return false;}occupato=true;$('tappe').style.opacity=.5;const pm=meta,pv=[...via];f();let ok=false;try{ok=await calcola(guida);}finally{occupato=false;$('tappe').style.opacity='';}
 if(!meta)return false;if(ok){salvaViaggio();mostraTappe();if(!guida)inquadra();return true;}if(giro){meta=pm;via=pv;}mostraTappe();return false;}
function mostraTappe(){const v=giro&&(!guida||elenco2);$('tappe').hidden=!v;if(!v)return;const g=giro,T=[...via,meta];
 $('tappe').innerHTML=(via.length?T.map((x,i)=>{const s=g.arrivi[i],t=g.tArr[i];return`<div class="ta"><span class="nu">${i+1}</span><span class="x"><b>${esc(x.n)}</b><small>${s!=null&&g.arrivi.length===T.length?km(Math.max(0,s-g.s))+(guida?'':' · '+durata(t)):''}</small></span>${i?`<button data-su="${i}" aria-label="Prima">↑</button>`:''}<button data-via="${i}" aria-label="Togli">✕</button></div>`;}).join(''):'')+`<button class="piut" data-piu="1">+ Aggiungi tappa</button><button class="piut" data-dorm="1">Dove fermarsi all'arrivo</button>`;}
$('tappe').onclick=e=>{const b=e.target.closest('button');if(!b)return;const T=[...via,meta];
 if(b.dataset.dorm){dormire();return;}
 if(b.dataset.piu){modoTappa=true;$('cerca').hidden=false;$('man').hidden=true;$('cerca').value='';$('cerca').placeholder='Quale tappa aggiungo?';elenco([],true);$('cerca').focus();return;}
 if(b.dataset.via!=null)cambiaTappe(()=>{T.splice(+b.dataset.via,1);meta=T.pop();via=T;});
 if(b.dataset.su!=null)cambiaTappe(()=>{const i=+b.dataset.su;[T[i-1],T[i]]=[T[i],T[i-1]];meta=T.pop();via=T;});};
// corsie: accese quelle da tenere; se vanno bene tutte non serve mostrarle
const DIRC={2:0,4:-135,8:-90,16:-45,32:45,64:90,128:135,256:-160,512:-45,1024:45};
function corsie(m){const L=m.lanes;if(!L||L.length<2)return'';const su=L.map(c=>c.active||0);if(!su.some(x=>x)||su.every(x=>x))return'';
 return'<div class="cor">'+L.map((c,i)=>`<svg viewBox="0 0 28 32" class="${su[i]?'si':''}">`+Object.keys(DIRC).filter(b=>c.directions&b).map(b=>`<g opacity="${su[i]&&!(su[i]&b)?.35:1}"><path d="M14 29V17"/><path transform="rotate(${DIRC[b]} 14 17)" d="M14 17V5M9 10l5-5 5 5"/></g>`).join('')+'</svg>').join('')+'</div>';}
let modoTappa=false;
function fineTappa(){modoTappa=false;$('cerca').placeholder='Dove andiamo?';$('cerca').value=meta?meta.n:'';aggiorna();}
function avanza(){const g=giro;if(!g)return;const q=pos.g;let m=null;
 // a parita' di distanza vince il tratto piu' vicino a dov'eravamo e nel verso di marcia (andata e ritorno sulla stessa strada)
 const cerca=(a,b)=>{for(let i=Math.max(0,a);i<Math.min(g.P.length-1,b);i++){const z=sulTratto(g.P,i,q);if(z.d>400)continue;const ds=g.S[i]+z.t*(g.S[i+1]-g.S[i])-g.s,gv=pos.grezza!=null&&g.S[i+1]-g.S[i]>3?Math.abs((rotta(g.P[i],g.P[i+1])-pos.grezza+540)%360-180):0;
  z.w=z.d+Math.min(60,Math.abs(ds)*.02)+(gv>110?70:0);if(!m||z.w<m.w){m=z;m.i=i;}}};
 let f=g.i;while(f<g.P.length-1&&g.S[f]<g.s+1500)f++;cerca(g.i-3,f+1);
 const lim=Math.max(45,Math.min(100,pos.acc*1.5));
 if(!m||m.d>lim){const v=m;m=null;cerca(0,g.P.length-1);if(!m||m.d>lim)m=v||m||{d:1e9,i:g.i,t:0};}
 if(m.d>lim){passate(g);g.fuori++;mostraPos(q,pos.dir);if(g.fuori>=4&&!occupato&&Date.now()-ultRic>15000){ultRic=Date.now();ricalcola();}aggiorna();return;}
 g.fuori=0;g.i=m.i;g.s=g.S[m.i]+m.t*(g.S[m.i+1]-g.S[m.i]);
 const p=[g.P[m.i][0]+(g.P[m.i+1][0]-g.P[m.i][0])*m.t,g.P[m.i][1]+(g.P[m.i+1][1]-g.P[m.i][1])*m.t];
 if(g.tot-g.s>3)pos.dir=rotta(p,avanti(g,m.i,g.s+18));mostraPos(p,pos.dir);
 passate(g);
 annuncia();avvisi();aggiorna();controllaTraffico();
 if(g.tot-g.s<35){mem('viaggio',null);parla('Siete arrivati');ferma();msg('Siete arrivati!',10);}}
function avanti(g,i,s){s=Math.min(s,g.tot);while(i<g.P.length-2&&g.S[i+1]<s)i++;const t=(s-g.S[i])/((g.S[i+1]-g.S[i])||1);return[g.P[i][0]+(g.P[i+1][0]-g.P[i][0])*t,g.P[i][1]+(g.P[i+1][1]-g.P[i][1])*t];}
let ultRic=0;
async function ricalcola(){const ok=await calcola(true);if(ok)parla('Ho ricalcolato la strada');}
const prossima=()=>{const g=giro;while(g.k<g.M.length-1&&(g.M[g.k].s<=g.s+5||g.M[g.k].salta))g.k++;return g.M[g.k];};
function annuncia(){const g=giro,m=prossima(),d=m.s-g.s,k=g.k,v=Math.max(pos.v,6),A=g.aut[g.i];
 if(m.muta)return;const n=dopo(g.M,k),pre=m.dire+(n&&n.d<Math.max(80,v*8)?', poi '+n.m.dire:'');
 if(d<v*7+20){if(!g.detto[k+'v']){g.detto[k+'v']=g.detto[k+'l']=1;parla(maiu(pre));}}
 else if(d<(A?1500:500)&&d>v*12&&!g.detto[k+'l']){g.detto[k+'l']=1;parla('Tra '+metri(d)+', '+m.dire);}}
function avvisi(){const g=giro,A=g.aut[g.i],v=g.velox.find(x=>x.s>g.s-20),d=v?v.s-g.s:1e9;
 if(d<(A?1200:600)&&!v.detto){v.detto=1;parla('Autovelox tra '+metri(Math.max(50,d))+(v.lim?', limite '+v.lim:''));}
 const c=g.code.find(x=>x.f>g.s),dc=c?c.s-g.s:1e9,h=[];
 if(d<(A?2000:1000))h.push(`<div class="av vx">Autovelox ${d<50?'qui':km(d)}${v.lim?' · limite '+v.lim:''}</div>`);
 if(c&&dc<30000)h.push(`<div class="av co" data-c="${g.code.indexOf(c)}">${c.tipo} ${dc<100?'qui':'tra '+km(dc)}${c.rit?' · +'+Math.max(1,Math.round(c.rit/60))+' min':''}</div>`);
 if(c&&dc<5000&&!c.detto){c.detto=1;parla((c.dubbia?'Strada forse chiusa':c.chiusa?'Strada segnalata chiusa':c.tipo)+' tra '+metri(Math.max(50,dc)));}
 $('avvisi').innerHTML=h.join('');
 const l=g.lim[g.i],k=Math.round(pos.v*3.6);$('vel').innerHTML=(l?`<div class="lim">${l}</div>`:'')+`<div class="mia ${l&&k>l+3?'troppo':''}"><b>${k}</b>km/h</div>`;}
let ultLista=0;
function aggiorna(){const g=giro;$('basso').hidden=!g;if(!g){document.body.classList.remove('guida');$('mini').hidden=true;}$('vel').hidden=$('avvisi').hidden=!guida;mostraScelte();$('cerca').hidden=guida&&!modoTappa;$('man').hidden=!guida||modoTappa;mostraTappe();$('imp').hidden=guida;$('centra').hidden=guida&&segui&&zoomMio==null;if(!g)return;
 if(guida){const m=prossima(),d=m.s-g.s,n=dopo(g.M,g.k);$('man').innerHTML=freccia(m)+`<div class="x"><div class="m">${d<25?'Ora':km(d)}</div><div class="t">${esc(m.fare)}</div>${m.dove?`<div class="d">${esc(m.dove)}</div>`:''}${d<(g.aut[g.i]?2000:500)&&corsie(m)||(n&&n.d<2000?`<div class="p">${freccia(n.m)}<span>${n.d<25?'poi subito':'dopo '+km(n.d)}: ${esc(n.m.breve||n.m.dire||n.m.fare)}</span></div>`:'')}</div>`;}
 const rit=ritResta(g),chi=!guida&&g.chiusa?' · un tratto è segnalato chiuso':'',resta=tempoResta(g)+rit,tr=trafErr&&op.tomtom?' · '+trafErr:g.traf?(rit>60?' · traffico +'+Math.round(rit/60)+' min':' · nessuna coda sulla strada'+(g.intorno&&g.intorno.length?' ('+g.intorno.length+' in zona)':'')):'';
 $('piede').innerHTML=`<div class="x"><b>${guida?'Arrivo '+ora(resta):durata(resta)}</b><br>${guida?'mancano '+km(g.tot-g.s)+' · '+durata(resta)+(rit>60?tr:''):km(g.tot)+(g.pedaggio?' · con pedaggio':' · senza pedaggio')+(chi&&rit<=60?'':tr)+chi+'<br>'+salite(g)}</div>`+(guida?`<button class="btn sec" id="sos">${elenco2?'Mappa':'Soste'}</button><button class="btn sec" id="stop">Fine</button>`:'<button class="btn sec" id="stop">Annulla</button><button class="btn" id="via">Parti</button>');
 $('stop').onclick=()=>guida?chiediFine():ferma();if($('sos'))$('sos').onclick=()=>{elenco2=!elenco2;ultLista=0;aggiorna();};
 $('lista').hidden=$('filtri').hidden=guida&&!elenco2;$('mini').hidden=!guida||elenco2;document.body.classList.toggle('guida',guida);
 if($('via'))$('via').onclick=parti;
 if(!guida||Date.now()-ultLista>2500){ultLista=Date.now();filtri();aggiornaLista();disegnaPoi();}}
async function sveglio(){try{if(guida&&!document.hidden)wl=await navigator.wakeLock.request('screen');}catch(e){}}
function parti(){guida=true;vis=null;zoomMio=null;elenco2=false;document.querySelectorAll('.maplibregl-compact-show').forEach(x=>{x.classList.remove('maplibregl-compact-show');x.removeAttribute('open');});scelte=[giro];ultTraf=giro.chiusa?0:Date.now();disegna();segui=true;sveglio();ultLista=0;parla('Si parte');if(!sim)avanza();aggiorna();if(sim)simula();}
function ferma(){guida=false;modoTappa=false;$('cerca').placeholder='Dove andiamo?';vis=arrivo=null;meta=null;via=[];giro=null;scelte=[];tutti=false;calcolo++;if(sim&&sim.t){clearInterval(sim.t);sim.t=null;}try{wl&&wl.release();}catch(e){}wl=null;if(window.speechSynthesis&&!document.hidden){/* lascia finire la frase */}
 $('cerca').value='';disegna();aggiorna();if(map)map.easeTo({pitch:0,bearing:0,padding:{top:0,bottom:0,left:0,right:0}});}
document.addEventListener('visibilitychange',()=>{if(!document.hidden){sveglio();if(!sim)collegaNoto();}else staccaBat();});
function simula(){sim.s=0;let G=giro;sim.t=setInterval(()=>{if(!giro)return;if(G!==giro){G=giro;sim.s=0;}
 sim.s+=sim.v*.5;const i=indiceDi(giro,sim.s,giro.i);const t=Math.min(1,(sim.s-giro.S[i])/((giro.S[i+1]-giro.S[i])||1)),a=giro.P[i],b=giro.P[i+1];
 nuovaPos([a[0]+(b[0]-a[0])*t+(sim.dev||0),a[1]+(b[1]-a[1])*t],Math.min(sim.v,25),rotta(a,b),8);},500);}

// ---------- scelta della meta ----------
let ct,cn=0;
$('cerca').onfocus=()=>{if(!$('cerca').value)elenco([],true);};
$('cerca').oninput=()=>{clearTimeout(ct);const q=$('cerca').value.trim();if(q.length<3){elenco([],true);return;}ct=setTimeout(()=>trova(q),450);};
async function trova(q){const n=++cn;try{const p=pos?`&lat=${pos.g[0].toFixed(1)}&lon=${pos.g[1].toFixed(1)}`:'';
 const j=await(await fetch(`${FOTON}?q=${encodeURIComponent(q)}&limit=8${p}`,{signal:AbortSignal.timeout(15000)})).json();if(n!==cn)return;
 elenco(j.features.map(f=>{const x=f.properties,st=x.street?x.street+(x.housenumber?' '+x.housenumber:''):'';return{n:x.name||st||q,s:[x.name?st:'',x.city&&x.city!==x.name?x.city:'',x.county,x.country].filter(Boolean).join(', '),g:[f.geometry.coordinates[1],f.geometry.coordinates[0]],...(f.properties.osm_key==='place'?{citta:f.properties.name}:{})};}));}
 catch(e){if(n===cn)msg('Ricerca non riuscita: manca la rete?');}}
let voci=[];
function elenco(l,casa){const vg=casa&&!meta?mem('viaggio'):null;voci=casa?(vg?[{n:'Riprendi: '+vg.meta.n,s:vg.via.length?'passando da '+vg.via.map(x=>x.n).join(', '):'Ultimo viaggio non finito',viaggio:vg}]:[]).concat(posti.map(x=>({...x,s:'Posto salvato',mio:1})),rec):l;$('ris').hidden=false;
 $('ris').innerHTML=(casa?`<div class="tit">${voci.length?'I tuoi posti e le ultime mete':'Scrivi un paese, una via o un campeggio'}</div>`:'')+voci.map((x,i)=>`<button class="r" data-v="${i}"><span class="x"><span class="n" style="display:block">${esc(x.n)}</span><span class="s" style="display:block">${esc(x.s)}</span></span></button>`).join('')+(!casa&&!l.length?'<div class="tit">Nessun risultato</div>':'')+'<div style="padding:14px"><button class="btn sec" data-v="x">Torna alla mappa</button></div>';}
$('ris').onclick=e=>{const b=e.target.closest('[data-v]');if(!b)return;$('ris').hidden=true;$('cerca').blur();cn++;if(b.dataset.v!=='x')vai(voci[b.dataset.v]);else if(modoTappa)fineTappa();};
async function vai(x){if(x.viaggio){meta=x.viaggio.meta;via=x.viaggio.via;$('cerca').value=meta.n;if(await calcola())inquadra();return;}
 if(modoTappa&&meta){fineTappa();if(await cambiaTappe(()=>aggiungi(x)))msg('Tappa aggiunta: '+x.n);return;}
 meta={n:x.n,s:x.s,g:x.g,...(x.citta?{citta:x.citta}:{})};via=[];$('cerca').value=x.n;rec=[meta,...rec.filter(r=>r.n!==x.n)].slice(0,8);mem('recenti',rec);if(await calcola()){salvaViaggio();inquadra();if(x.citta)dormire(true);}}
// ---------- dove fermarsi a destinazione: aree camper e parcheggi vicino alla meta ----------
async function dormire(auto){const m=meta;if(!m)return;const c0=m.centro||m.g,nome=(m.citta||m.n).replace(/^.* · /,'');let l=[];
 try{if(!indice)indice=await(await fetch('p/indice.json')).json();const ci=new Set(indice.celle),ks=new Set();for(const a of[-.07,0,.07])for(const b of[-.1,0,.1]){const k=Math.floor((c0[0]+a)*2)+'_'+Math.floor((c0[1]+b)*2);if(ci.has(k))ks.add(k);}
  l=(await Promise.all([...ks].map(cella))).flat().filter(x=>x[0]==='c'||x[0]==='p').map(x=>({t:x[0],g:[x[1],x[2]],n:x[3],h:x[4],pag:x[5],sca:x[0]==='c'&&x[6],cam:x[0]==='p'&&x[6],m:dist(c0,[x[1],x[2]])}));
 }catch(e){if(!auto)msg('Parcheggi non caricati: manca la rete?');return;}
 if(meta!==m)return;
 // aree camper e parcheggi dove i camper sono ammessi; i parcheggi normali solo se hanno un nome, mai con sbarre piu' basse di Osvaldo
 const ok=p=>!p.h||p.h>=OSV.height,vic=(a,b)=>a.m-b.m,C=l.filter(p=>(p.t==='c'||p.cam)&&ok(p)&&p.m<8000).sort(vic).slice(0,6),N=l.filter(p=>p.t==='p'&&!p.cam&&p.n&&ok(p)&&p.m<2000).sort(vic).filter((p,i,L)=>!L.slice(0,i).some(q=>dist(p.g,q.g)<120)).slice(0,C.length>2?3:5);
 if(!C.length&&!N.length){if(!auto)msg('Nessun parcheggio trovato vicino a '+nome);return;}
 const T=[...C,...N],r=(p,i)=>{const a=[];if(p.n)a.push(p.t==='c'?'Area camper':'Parcheggio');if(p.pag!=null)a.push(p.pag?'a pagamento':'gratis');if(p.sca)a.push('carico/scarico');if(p.h)a.push('altezza '+String(p.h).replace('.',',')+' m');
  return`<button class="r" data-d="${i}" style="padding-left:0;padding-right:0"><span class="b ${p.t==='c'||p.cam?'c':'p'}">${IC[p.t]}</span><span class="x"><span class="n" style="display:block">${esc(titolo(p))}</span><span class="s" style="display:block">${a.join(' · ')||'nessun dettaglio'}</span></span><span class="k">${km(p.m)}<small style="color:var(--tx2)">dal centro</small></span></button>`;};
 foglio(`<h2>Dove vi fermate a ${esc(nome)}?</h2>${C.length?'<div class="tit" style="padding-left:0">Per camper</div>'+C.map(r).join(''):''}${N.length?'<div class="tit" style="padding-left:0">Altri parcheggi: camper non garantiti, occhio a sbarre e divieti</div>'+N.map((p,i)=>r(p,i+C.length)).join(''):''}<div class="g"><a class="btn sec" target="_blank" rel="noopener noreferrer" href="https://park4night.com/it/search?lat=${c0[0].toFixed(5)}&lng=${c0[1].toFixed(5)}&z=14">Park4night</a><button class="btn" id="chi">${m.centro?'Lascia così':'Vai in centro'}</button></div>`);
 $('chi').onclick=chiudi;document.querySelectorAll('[data-d]').forEach(b=>b.onclick=async()=>{chiudi();const p=T[b.dataset.d];
  if(await cambiaTappe(()=>{meta={n:titolo(p)+' · '+nome,s:NOMI[p.t],g:p.g,centro:c0,citta:nome};})){if(!guida)$('cerca').value=meta.n;msg('Destinazione: '+titolo(p)+', '+nome);}});}

// ---------- dettaglio, opzioni ----------
const foglio=h=>{$('foglio').innerHTML=h;$('foglio').hidden=false;};const chiudi=()=>$('foglio').hidden=true;
// ---------- conferme di uscita ----------
function chiediFine(){foglio('<div id="ffine"></div><h2>Fermare la navigazione?</h2><p>Se tocchi per sbaglio, tra 10 secondi si continua da soli.</p><div class="g"><button class="btn sec" id="fine">Sì, ferma</button><button class="btn" id="chi">Continua</button></div>');
 const q=$('ffine');$('chi').onclick=chiudi;$('fine').onclick=()=>{chiudi();ferma();};setTimeout(()=>{if($('ffine')===q&&!$('foglio').hidden)chiudi();},10000);}
// il tasto indietro del telefono arriva qui invece di chiudere subito l'app: serve una voce in piu' nella cronologia
const arma=()=>{if(history.state!=='dentro')history.pushState('dentro','');};
addEventListener('pointerdown',e=>{if(!e.target.closest('#esci'))arma();},{capture:true});
function chiediUscita(){foglio('<div id="fesci"></div><h2>Uscire da Naviga?</h2><p>Per uscire puoi anche premere di nuovo indietro.</p><div class="g"><button class="btn sec" id="esci">Esci</button><button class="btn" id="chi">Resta</button></div>');
 $('chi').onclick=chiudi;$('esci').onclick=()=>{staccaBat();window.close();setTimeout(()=>msg('Premi ancora indietro per uscire',6),400);};}
addEventListener('popstate',()=>{if(history.state==='dentro')return;
 if(!$('foglio').hidden){if($('fesci')){history.back();return;}$('foglio').innerHTML='';chiudi();}
 else if(!$('ris').hidden){$('ris').hidden=true;$('cerca').blur();if(modoTappa)fineTappa();}
 else if(guida&&elenco2){elenco2=false;ultLista=0;aggiorna();}
 else if(guida)chiediFine();
 else if(giro)ferma();
 else{chiediUscita();return;}
 arma();});
function dettaglio(p){const h=[];
 if(p.t==='f'){h.push(`<p>Gasolio self: <b>${p.self?p.self.toFixed(3).replace('.',',')+' €':'non indicato'}</b> · servito: <b>${p.serv?p.serv.toFixed(3).replace('.',',')+' €':'non indicato'}</b></p><p>Prezzo comunicato${p.q?' il '+esc(p.q.split('-').reverse().join('/')):' al Ministero'}</p>`);}
 if(giro&&p.s!=null)h.push(`<p>Ci arrivi tra <b>${km(vicinanza(p))}</b> · ${p.dev>=90000?'non raggiungibile con le misure di Osvaldo':p.dev>150?'andarci e tornare sulla strada allunga il viaggio di '+km(p.dev):p.d>60&&p.dev==null?'a '+km(p.d)+' dalla strada, in linea d\'aria':'lungo la strada'}${p.aut&&p.d>300?' · serve uscire dall\'autostrada':''}</p>`);
 if(p.pag!=null)h.push(`<p>${p.pag?'A pagamento':'Gratuito'}</p>`);if(p.sca)h.push('<p>Carico/scarico presente</p>');if(p.cam)h.push('<p>I camper sono ammessi</p>');
 if('ch'.includes(p.t)||p.t==='p')h.push(p.h?`<p>Altezza massima ${String(p.h).replace('.',',')} m</p>`:'<p class="w">Altezza non verificata: attenzione alle sbarre</p>');
 const salvato=posti.findIndex(x=>dist(x.g,p.g)<30);
 foglio(`<h2>${esc(titolo(p))}</h2>${h.join('')}<div class="g"><button class="btn" id="qui">Portami qui</button><a class="btn sec" target="_blank" rel="noopener noreferrer" href="https://park4night.com/it/search?lat=${p.g[0].toFixed(5)}&lng=${p.g[1].toFixed(5)}&z=15">Park4night</a><button class="btn sec" id="sal">${salvato<0?'Salva posto':'Togli dai salvati'}</button><button class="btn sec" id="chi">Chiudi</button></div>`);
 $('chi').onclick=chiudi;
 $('sal').onclick=()=>{if(salvato<0){const n=prompt('Nome del posto',titolo(p));if(!n)return;posti.push({n,g:p.g});}else posti.splice(salvato,1);mem('posti',posti);chiudi();msg(salvato<0?'Posto salvato':'Posto tolto');};
 $('qui').onclick=async()=>{chiudi();const x={n:titolo(p),s:NOMI[p.t],g:p.g};if(!meta){vai(x);return;}if(await cambiaTappe(()=>aggiungi(x)))msg('Tappa aggiunta: '+x.n);};}
$('imp').onclick=()=>{foglio(`<h2>Opzioni</h2><label>Evita le salite ripide<input type="checkbox" id="o2" ${op.salite?'checked':''}></label><label>Evita le strade sterrate<input type="checkbox" id="o3" ${op.sterrate?'':'checked'}></label><label>Colori<select id="o8">${[['auto','Automatici'],['chiaro','Sempre chiari'],['scuro','Sempre scuri']].map(([v,t])=>`<option value="${v}" ${(op.tema||'auto')===v?'selected':''}>${t}</option>`).join('')}</select></label><label>Voce<select id="o5"><option value="">Quella del telefono</option>${vociIt().map((v,i)=>`<option value="${esc(v.voiceURI)}" ${v.voiceURI===op.vociURI?'selected':''}>Voce ${i+1}${v.localService?'':' (serve rete)'}</option>`).join('')}</select></label><label>Parla più lentamente<input type="checkbox" id="o6" ${op.lenta===false?'':'checked'}></label><label>Abbassa musica e podcast<input type="checkbox" id="o7" ${op.abbassa===false?'':'checked'}></label><button class="btn sec" id="asc" style="width:100%;margin:10px 0">Ascolta la voce</button><p id="eas" style="font-size:12.5px"></p><label>Chiave traffico<input id="o4" type="text" autocomplete="off" autocapitalize="off" autocorrect="off" spellcheck="false" placeholder="TomTom" value="${esc(op.tomtom)}"></label><button class="btn sec" id="ptt" style="width:100%;margin:10px 0 4px">Prova la chiave</button><p id="ett">${op.tomtom?`Richieste usate questo mese: ${contaT(0)} su 2500`:''}</p>${trafErr?`<p class="w">${esc(trafErr)}</p>`:''}${navigator.bluetooth&&!navigator.bluetooth.getDevices?'<p class="w">Batteria automatica: Chrome qui non ricorda la centralina. Apri chrome://flags, cerca Web Bluetooth, attiva "new permissions backend" e riavvia Chrome.</p>':''}<p>Misure usate: altezza 3,50 m, lunghezza 6,80 m, larghezza 2,50 m, peso 3,5 t.</p><p>L'app evita i divieti segnati sulla mappa. Se ne manca uno non lo sa: comandano sempre i cartelli.</p><p>Soste © OpenStreetMap${indice?' ('+esc(indice.soste)+')':''}, prezzi MIMIT.</p><div class="g"><button class="btn sec" id="pr">${sim?'Fine prova':'Prova da fermo'}</button><button class="btn" id="chi">Fatto</button></div>`);
 const leggiVoce=()=>{op.vociURI=$('o5').value;op.lenta=$('o6').checked;op.abbassa=$('o7').checked;salvaOp();};$('ptt').onclick=async()=>{const e=$('ett');op.tomtom=$('o4').value.replace(/\s+/g,'');$('o4').value=op.tomtom;op.ttNuovo=undefined;salvaOp();if(!op.tomtom){e.textContent='Prima incolla la chiave qui sopra';return;}e.textContent='Provo…';try{const v=await chiediT('11,45,12,46');trafErr='';chiaveNuova=true;salvaOp();e.textContent=`Funziona: ${v.length} segnalazioni di traffico in Veneto adesso`;}catch(x){e.textContent=/non accettata/.test(x.message)?await diagnosiT():x instanceof TypeError?'TomTom non risponde: manca la rete?':x.message;}};$('asc').onclick=()=>{leggiVoce();const x=op.voce;op.voce=true;parla('Tra 300 metri, svolta a sinistra. Poi entra nella rotonda e prendi la 2a uscita.');op.voce=x;};
 $('o8').onchange=()=>{op.tema=$('o8').value;salvaOp();tema();};$('chi').onclick=()=>{leggiVoce();const pr=JSON.stringify(op);op.salite=$('o2').checked;op.sterrate=!$('o3').checked;op.tomtom=$('o4').value.trim();const c=pr!==JSON.stringify(op)||chiaveNuova;chiaveNuova=false;salvaOp();chiudi();if(c&&meta)calcola().then(k=>k&&inquadra());};
 $('pr').onclick=()=>{if(sim){sim=null;ferma();msg('Prova finita');}else{sim={v:25,s:0};msg('Prova: scegli una meta e premi Parti, il viaggio è finto',8);}chiudi();};};
const mostraVoce=()=>{$('voce').innerHTML=I('<path d="M4 9v6h4l5 4V5L8 9z"/>'+(op.voce?'<path d="M16.500 8.500a5 5 0 0 1 0 7M19 6a9 9 0 0 1 0 12"/>':'<path d="M17 9l5 6M22 9l-5 6"/>'));$('voce').setAttribute('aria-label',op.voce?'Voce accesa':'Voce spenta');};
$('voce').onclick=()=>{op.voce=!op.voce;salvaOp();mostraVoce();if(op.voce)parla('Voce accesa');else if(window.speechSynthesis){++parlaN;speechSynthesis.cancel();lasciaAudio();}};
const ingrandisci=d=>{if(!map)return;const z=Math.max(5,Math.min(19,(incrocio?map.getZoom():zoomMio??map.getZoom())+d));if(guida){zoomMio=z;zoomK=giro?giro.k:-1;$('centra').hidden=false;if(segui&&pos)mostraPos(giro?avanti(giro,giro.i,giro.s):pos.g,pos.dir);else map.easeTo({zoom:z,duration:300});}else map.easeTo({zoom:map.getZoom()+d,duration:300});};
$('piu').onclick=()=>ingrandisci(.8);$('meno').onclick=()=>ingrandisci(-.8);
$('centra').onclick=()=>{segui=true;zoomMio=null;if(guida){mostraPos(pos.g,pos.dir);aggiorna();}else if(pos&&map)map.easeTo({center:[pos.g[1],pos.g[0]],zoom:14});else msg('Aspetto la posizione dal GPS…');};
if(map)map.on('moveend',()=>{$('centra').hidden=guida&&segui&&zoomMio==null;});

// ---------- gasolio qui vicino (anche senza meta) ----------
const LITRI=50,CONSUMO=.11; // pieno tipico e litri per km: servono solo a capire se conviene allungare
async function gasolioVicino(){if(!pos){msg('Aspetto la posizione dal GPS…');return;}
 foglio('<h2>Gasolio qui vicino</h2><p>Cerco i prezzi…</p>');const qui=pos.g;
 try{if(!indice)indice=await(await fetch('p/indice.json')).json();const ci=new Set(indice.celle),ks=new Set();for(const a of[-.23,0,.23])for(const b of[-.32,0,.32]){const k=Math.floor((qui[0]+a)*2)+'_'+Math.floor((qui[1]+b)*2);if(ci.has(k))ks.add(k);}
  let l=(await Promise.all([...ks].map(k=>cella(k).catch(()=>[])))).flat().filter(x=>x[0]==='f'&&!x[6]).map(x=>({t:'f',g:[x[1],x[2]],n:x[3],self:x[4],serv:x[5],min:Math.min(x[4]||9,x[5]||9),q:x[7],aria:dist(qui,[x[1],x[2]])})).filter(p=>p.aria<25000);
  if(!l.length){foglio('<h2>Gasolio qui vicino</h2><p>Nessun distributore trovato entro 25 km, oppure manca la rete.</p><button class="btn" id="chi">Chiudi</button>');$('chi').onclick=chiudi;return;}
  const costo=(p,m)=>p.min*LITRI+2*m/1000*CONSUMO*p.min;l.sort((a,b)=>costo(a,a.aria*1.3)-costo(b,b.aria*1.3));l=l.slice(0,20);
  let veri=true;try{const da={lat:qui[0],lon:qui[1]};if(pos.dir!=null&&pos.v>3){da.heading=Math.round(pos.dir);da.heading_tolerance=60;}
   const j=await valhalla('sources_to_targets',{sources:[da],targets:l.map(p=>({lat:p.g[0],lon:p.g[1]})),costing:'auto',costing_options:{auto:{...AUTO(),exclude_unpaved:false}},units:'kilometers'});j.sources_to_targets[0].forEach((x,i)=>{l[i].km=x.distance==null?null:x.distance*1000;l[i].min_=x.time;});l=l.filter(p=>p.km!=null&&p.km<30000);if(!l.length)throw 0;}catch(e){veri=false;l.forEach(p=>{p.km=p.aria*1.3;});}
  l.sort((a,b)=>costo(a,a.km)-costo(b,b.km));const eco=l.reduce((a,b)=>b.min<a.min?b:a),top=l.slice(0,6);if(!top.includes(eco))top.push(eco);
  if($('foglio').hidden)return;
  foglio(`<h2>Gasolio qui vicino</h2><p>In ordine di convenienza, contando la strada per arrivarci.${veri?'':' Distanze stimate: manca la rete.'}</p>`+top.map((p,i)=>`<button class="r" data-g="${i}" style="padding-left:0;padding-right:0"><span class="b f">${IC.f}</span><span class="x"><span class="n" style="display:block">${esc(p.n)}</span><span class="s" style="display:block">${i===0?'conviene di più · ':p===eco?'prezzo più basso · ':''}${p.self&&p.self<=(p.serv||9)?'self':'servito'}${p.q?' · prezzo del '+esc(p.q.split('-').reverse().join('/')):''}</span></span><span class="k"><span style="color:var(--${i===0?'c':'f'})">${p.min.toFixed(3).replace('.',',')} €</span><small style="color:var(--tx2)">${km(p.km)}${p.min_?' · '+durata(p.min_*LENTO):''}</small></span></button>`).join('')+'<div class="g"><button class="btn sec" id="chi" style="grid-column:1/-1">Chiudi</button></div>');
  $('chi').onclick=chiudi;document.querySelectorAll('[data-g]').forEach(b=>b.onclick=async()=>{chiudi();const p=top[b.dataset.g],x={n:p.n+' (gasolio)',s:'Distributore',g:p.g};if(!meta){await vai(x);if(giro)parti();return;}if(await cambiaTappe(()=>via.unshift(x)))msg('Prima passiamo dal distributore: '+p.n);});
 }catch(e){foglio('<h2>Gasolio qui vicino</h2><p>Ricerca non riuscita: manca la rete?</p><button class="btn" id="chi">Chiudi</button>');$('chi').onclick=chiudi;}}
$('gas').onclick=gasolioVicino;

// ---------- batteria (sola lettura: qui non parte nessun comando) ----------
const SVC='b011a000-0e5a-4d1d-9a6e-0a5a1d0b011a',DATI='b011a001-0e5a-4d1d-9a6e-0a5a1d0b011a';let dev=null,batT=0;
function mostraBat(dv){if(dv.byteLength<20)return;batT=Date.now();const v=dv.getUint16(4,true),a=dv.getInt16(6,true),s=dv.getUint16(8,true),vm=dv.getUint16(10,true),nd=x=>x.toFixed(1).replace('.',',');
 const A=a===0x7FFF?NaN:a/100,M=vm===0xFFFF?NaN:vm/100;ultBat={soc:s===0xFFFF?NaN:s/10,v:v===0xFFFF?NaN:v/100,a:A,m:M};
 const S=ultBat.soc,ok=!isNaN(S),col=!ok?'#8A8881':S<20?'#E5484D':S<45?'#F0901E':'#2FA36B',su=A>.3,giu=A<-.3,h=giu?S/-A:su&&S<99?(100-S)/A:0,t=!ok||!h?'':h>=48?Math.round(h/24)+' g':h>=1?Math.round(h)+' h':Math.round(h*60)+' min';
 const mc=isNaN(M)?'#8A8881':M>=12.2?'#2FA36B':M>=11.9?'#F0901E':'#E5484D';
 $('bat').className='viva';$('bat').setAttribute('aria-label','Batteria servizi '+(ok?Math.round(S)+'%':'sconosciuta'));
 $('bat').innerHTML=`<span class="b1"><svg viewBox="0 0 48 22"><rect x="1" y="1" width="42" height="20" rx="5.500" fill="none" stroke="currentColor" stroke-width="1.800" opacity=".55"/><path d="M45 7.500v7a4 4 0 0 0 0-7z" fill="currentColor" opacity=".55"/><rect x="4" y="4" width="${ok?Math.max(2,36*Math.min(100,S)/100).toFixed(1):0}" height="14" rx="3" fill="${col}"/>${su?'<path d="M24.500 3.500l-7 8.500h5l-1.500 6.500 7-8.500h-5z" fill="#fff" stroke="#1F1E1D" stroke-width=".7"/>':''}</svg><b>${ok?Math.round(S)+'%':'–'}</b></span><span class="b2">${isNaN(A)?'–':su?`<i style="color:#2FA36B">▲</i> ${A<10?nd(A):Math.round(A)} A${t?' · piena '+t:''}`:giu?`<i style="color:#F0901E">▼</i> ${A>-10?nd(-A):Math.round(-A)} A${t?' · '+t:''}`:'a riposo'}</span><span class="b2">motore ${isNaN(M)?'–':nd(M)+' V'} <i style="color:${mc}">●</i></span>`;if($('fbat'))spiegaBat();}
let ultBat=null;
function spiegaBat(){const u=ultBat;if(!u)return;const n=(x,d=1)=>x.toFixed(d).replace('.',','),ah=u.soc; // batteria da 100 Ah: 1% = 1 Ah
 const h=u.a<-.3?ah/-u.a:u.a>.3?(100-u.soc)/u.a:0,t=h>=48?Math.round(h/24)+' giorni':h>=1?Math.round(h)+' ore':Math.round(h*60)+' minuti';
 foglio(`<div id="fbat"></div><h2>Batteria di Osvaldo</h2><p><b>Servizi: ${isNaN(u.soc)?'–':Math.round(u.soc)+'%'}</b> · ${isNaN(u.v)?'–':n(u.v,2)+' V'}<br>${isNaN(u.a)?'Corrente non disponibile':u.a>.3?`Entrano ${n(u.a)} A${u.soc<99?', piena tra circa '+t:''}`:u.a<-.3?`Escono ${n(-u.a)} A, a questo ritmo dura circa ${t}`:'Non entra e non esce quasi niente'}</p><p><b>Motore: ${isNaN(u.m)?'–':n(u.m)+' V'}</b> · ${isNaN(u.m)?'':u.m>=13.3?'in carica':u.m>=12.2?'a posto':u.m>=11.9?'bassa':'scarica'}</p><div class="g"><button class="btn sec" id="stac">Scollega</button><button class="btn" id="chi">Chiudi</button></div>`);
 $('chi').onclick=()=>{$('foglio').innerHTML='';chiudi();};$('stac').onclick=()=>{mem('bat',0);voglioB=false;staccaBat();$('foglio').innerHTML='';chiudi();};}
const batOff=t=>{$('bat').className='';$('bat').innerHTML='<b>Batteria</b>'+t;};
async function collegaBat(d){dev=d;batOff('collegamento…');d.ongattserverdisconnected=()=>{batT=0;batOff('scollegata');if(!cercaB)setTimeout(collegaNoto,2000);};
 const s=await(await d.gatt.connect()).getPrimaryService(SVC),c=await s.getCharacteristic(DATI);c.addEventListener('characteristicvaluechanged',e=>mostraBat(e.target.value));await c.startNotifications();}
let cercaB=false,ascoltoB=null,voglioB=true;
async function collegaNoto(){if(!mem('bat')||!voglioB||cercaB||document.hidden||!navigator.bluetooth||(dev&&dev.gatt.connected))return;cercaB=true;
 try{let d=dev;if(!d){if(!navigator.bluetooth.getDevices){batOff('tocca per collegare');return;}const l=await navigator.bluetooth.getDevices();d=l[0];}
  if(!d){batOff('tocca per collegare');return;}batOff('cerco Osvaldo…');
  // prima si aspetta di sentire la centralina (fino a 12 s), poi ci si collega
  if(d.watchAdvertisements){if(ascoltoB)ascoltoB.abort();ascoltoB=new AbortController();try{const sentita=new Promise(r=>{d.addEventListener('advertisementreceived',r,{once:true});setTimeout(r,12000);});await d.watchAdvertisements({signal:ascoltoB.signal});await sentita;}catch(e){}try{ascoltoB.abort();}catch(e){}}
  for(let i=0;i<4&&!document.hidden&&voglioB;i++){try{await Promise.race([collegaBat(d),new Promise((_,r)=>setTimeout(()=>r(new Error('tempo')),15000))]);return;}catch(e){try{d.gatt.disconnect();}catch(x){}await new Promise(r=>setTimeout(r,2000));}}
  batOff('non la trovo, riprovo');
 }catch(e){batOff('tocca per collegare');}finally{cercaB=false;}}
setInterval(collegaNoto,45000);setInterval(tema,1000);
function staccaBat(){try{if(dev&&dev.gatt.connected)dev.gatt.disconnect();}catch(e){}}
$('bat').onclick=async()=>{if(!navigator.bluetooth){msg('Qui non c\'è il Bluetooth: apri con Chrome su Android');return;}if(dev&&dev.gatt.connected){spiegaBat();return;}try{const d=await navigator.bluetooth.requestDevice({filters:[{services:[SVC]}]});cercaB=true;voglioB=true;try{await collegaBat(d);mem('bat',1);}finally{cercaB=false;}if(!navigator.bluetooth.getDevices)msg('Batteria collegata. Questo Chrome non la ricorda: vedi Opzioni',8);}catch(e){batOff('tocca per collegare');if(e.name!=='NotFoundError')msg('Batteria non collegata: '+e.message);}};
setInterval(()=>{if(batT&&Date.now()-batT>30000){batT=0;batOff('dati fermi');}if(guida&&!sim&&Date.now()-ultimoGps>12000&&!inGalleria())msg('Segnale GPS assente');},5000);

// ---------- in guida i pulsanti si raccolgono in uno solo dopo 8 secondi senza toccarli ----------
const FAB=document.querySelector('.fab');let toccoFab=0,eraGuida=false;
function raccogli(si){FAB.classList.toggle('raccolti',si);if(!si)toccoFab=Date.now();}
FAB.addEventListener('pointerdown',()=>{toccoFab=Date.now();});$('veloci').onclick=()=>raccogli(false);
setInterval(()=>{if(guida!==eraGuida){eraGuida=guida;raccogli(false);}FAB.classList.toggle('muta',!op.voce);if(guida&&!FAB.classList.contains('raccolti')&&Date.now()-toccoFab>8000)raccogli(true);},500);

tema();mostraVoce();aggiorna();gps();collegaNoto();fetch('p/indice.json').then(r=>r.json()).then(j=>indice=j).catch(()=>{});
if('serviceWorker'in navigator&&!Q.has('nosw'))navigator.serviceWorker.register('sw.js').catch(()=>{});
