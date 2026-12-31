(function(){
  const H=['054be0048bda5433d4c915251c1a891368f83438313e729b70c2afeaa1d44208', 'b6c8ef62dc0b702fc0563b79c1703e1250acc12295b06b77c4eb93a0d08c4f76', '2afd25e40c9328bd5d619eabe66afc7012b5cd4e848f42901986b2995a454779', '2948e6c4ae5e3fa336ae76628db24dd305d37a36c8b1ba74ace160c3e75ef65b', '98487b670a3faf119ef6bcd9aa82919fb931a080edd25efc321934b7cd0154b3', 'da76abd92cd174c186474cfba1b42987a5df1e482bc4c43dde0871d017b68cb7'], KEY='leanbot-codes';
  async function sha(s){const b=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(s));return [...new Uint8Array(b)].map(x=>x.toString(16).padStart(2,'0')).join('');}
  let codes=[];   // gelöste Codes der Reihe nach; im localStorage und in den Links (#k=...), damit es auch bei file:// klappt
  function load(){ let a=[],b=[]; try{a=JSON.parse(localStorage.getItem(KEY)||'[]');}catch(e){}
    const m=location.hash.match(/k=([^&]*)/); if(m) b=decodeURIComponent(m[1]).split(',');
    return a.length>=b.length?a:b; }
  async function check(list){ const ok=[]; for(let i=0;i<list.length&&i<6;i++){ if(await sha(String(list[i]).toUpperCase())===H[i]) ok.push(String(list[i]).toUpperCase()); else break; } return ok; }
  function save(){ try{localStorage.setItem(KEY,JSON.stringify(codes));}catch(e){} }
  function render(){
    const done=codes.length;
    document.querySelectorAll('.lb-page[data-m], .lb-list li[data-m]').forEach(el=>{
      const m=+el.dataset.m; el.classList.toggle('locked',m>done); el.classList.toggle('solved',m<done);
      const s=el.querySelector('.lb-state'); if(s) s.textContent=m<done?'✅':(m>done?'🔒':'▶');
    });
    document.querySelectorAll('.lb-code').forEach(f=>{const m=+f.dataset.m; f.style.display=m<done?'none':''; const n=f.parentNode.querySelector('.lb-next'); if(n) n.style.display=m<done?'':'none';});
    const c=document.getElementById('lb-count'); if(c) c.textContent=done;
    const k=codes.length?'#k='+encodeURIComponent(codes.join(',')):'';
    document.querySelectorAll('a[href]').forEach(a=>{const h=a.getAttribute('href'); if(/^(index|m\d|geschafft)\.html(#.*)?$/.test(h)) a.setAttribute('href',h.split('#')[0]+k);});
  }
  document.querySelectorAll('.lb-code').forEach(f=>f.addEventListener('submit',async e=>{
    e.preventDefault();
    const m=+f.dataset.m, msg=f.querySelector('.lb-msg'), c=f.querySelector('input').value.trim().toUpperCase();
    if(m<=codes.length && await sha(c)===H[m]){codes=codes.slice(0,m);codes.push(c);save();render();}
    else {msg.textContent='❌ Der Code stimmt nicht.';msg.style.color='#c00';}
  }));
  const r=document.getElementById('lb-reset');
  if(r) r.addEventListener('click',()=>{if(confirm('Fortschritt wirklich zurücksetzen?')){codes=[];save();history.replaceState(null,'',location.pathname);render();}});
  check(load()).then(ok=>{codes=ok;save();render();});
})();
