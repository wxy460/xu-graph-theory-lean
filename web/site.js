"use strict";
document.querySelectorAll("base[href]").forEach(base => base.removeAttribute("href"));
const $ = id => document.getElementById(id);
const db = JSON.parse($("data").textContent);
const repo = "https://github.com/" + db.repo;
const sections = Object.fromEntries(db.sections.map(s => [s.section, s.title]));
const states = {proved:"已证明", defined:"已定义或构造", corrected:"已证修正版", partial:"部分完成", stated:"仅陈述", indexed:"仅索引"};
const all = db.targets, index = new Map(all.map(r => [r.id, r]));
const chapter = r => r.section.split(".")[0];
const escapeHTML = s => String(s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;");
const norm = s => s.normalize("NFKC").toLowerCase().replace(/\s+/g,"");
const heading = r => r.kind + (r.number ? " " + r.number : "");
const names = r => r.declarations.split(" ").filter(Boolean);
const rev = db.rev === "local" ? "main" : db.rev;
let selected = index.get(location.hash.slice(1)) || index.get("thm-1.3.2") || all[0];
let filtered = all, pdfURL = "", timer;
const mobile = () => matchMedia("(max-width:680px)").matches;
const corpus = new Map(all.map(r => [r, norm([heading(r), r.title, r.note, r.section,
  sections[r.section], sections[chapter(r)], r.id, r.declarations,
  ...names(r).map(n => db.declarations[n].signature)].join(" "))]));
function graph(large) {
  const points = [];
  for (const radius of [43,21]) for (let i=0; i<5; i++) {
    const a = (2*i/5-.5)*Math.PI;
    points.push([50+radius*Math.cos(a),52+radius*Math.sin(a)]);
  }
  let content = "";
  for (let i=0; i<5; i++) for (const [x,y] of [[i,(i+1)%5],[i,i+5],[i+5,5+(i+2)%5]]) {
    content += '<line x1="'+points[x][0]+'" y1="'+points[x][1]+'" x2="'+points[y][0]+'" y2="'+points[y][1]+'"/>';
  }
  points.forEach(([x,y],i) => {
    const label = (i<5?"x":"y")+(i%5+1);
    content += '<g><title>'+label+'</title><circle fill="var(--surface)" r="'+(large?3.7:5)+'" cx="'+x+'" cy="'+y+'"/>';
    if (large) content += '<text stroke="none" fill="currentColor" x="'+x+'" y="'+(y+1.15)+'" font-size="3.5" text-anchor="middle">'+label+'</text>';
    content += '</g>';
  });
  return '<svg role="img" aria-label="Petersen 图" viewBox="0 0 100 100" stroke="currentColor" stroke-width="'+(large?.65:2.8)+'">'+content+'</svg>';
}
function drawExercise({name, vertices, directed, edges, n}) {
  const order = n===1 ? vertices : n===2 ? (name==="B" ? ["00","01","11","10"] : ["01","12","20","02","21","10"]) : {
    B: "000 001 011 101 111 110 100 010",
    K: "010 101 012 120 121 212 210 021 102 020 202 201",
  }[name]?.split(" ") || vertices;
  const locations = new Map(order.map((v,i) => {
    if(name==="Q") {
      const r=v[0]==="1"?46:112;
      return [v,[v[1]==="1"?r:-r,v[2]==="1"?r:-r]];
    }
    const angle=(2*i/order.length-.5)*Math.PI, r=name==="B"?96:119;
    return [v, [r*Math.cos(angle), r*Math.sin(angle)]];
  }));
  const shown = edges.filter(([u,v])=>directed || u<=v);
  const arrow="arrow"+name;
  const paths = shown.map(([u,v])=>{
    const [x,y]=locations.get(u), [a,b]=locations.get(v);
    let path;
    if(u===v) {
      const d=Math.sign(y);
      path='M-12 '+(y+13*d)+' C-47 '+(y+64*d)+' 47 '+(y+64*d)+' 14 '+(y+16*d);
    } else {
      const dx=a-x,dy=b-y;
      const bend=directed && edges.some(([p,q])=>p===v && q===u) ? 17/Math.hypot(dx,dy) : 0;
      const cx=(x+a)/2-bend*dy, cy=(y+b)/2+bend*dx;
      const s=(directed?21:18)/Math.hypot(cx-a,cy-b);
      path='M'+x+' '+y+' Q'+cx+' '+cy+' '+(a+s*(cx-a))+' '+(b+s*(cy-b));
    }
    return '<path data-u="'+u+'" data-v="'+v+'" d="'+path+'"'+(directed?' marker-end="url(#'+arrow+')"':'')+'><title>'+u+(directed?' → ':' — ')+v+'</title></path>';
  }).join("");
  const nodes=vertices.map(v=>{
    const [x,y]=locations.get(v);
    return '<g transform="translate('+x+','+y+')"><circle r="18"/><text y="4">'+v+'</text></g>';
  }).join("");
  const caption=(n ? name+'(2,'+n+')' : name)+' · '+vertices.length+' 个顶点，'+shown.length+' 条'+(directed?'弧':'边');
  return '<figure><svg role="img" aria-label="'+caption+'" viewBox="-154 -154 308 308">'+
    '<defs><marker id="'+arrow+'" orient="auto" markerWidth="8" markerHeight="7" refX="6" refY="3.5"><polygon points="0 0,7 3.5,0 7,1.6 3.5" fill="var(--accent)"/></marker></defs>'+
    paths+nodes+'</svg><figcaption>'+caption+'</figcaption></figure>';
}
const molecules=["甲烷","乙烷","丙烷","正丁烷","异丁烷"];
function moleculePanel(){
  return '<figure id="molecule"><figcaption>'+
    '<div>'+molecules.map((name,i)=>'<button data-mol="'+i+'">'+name+'</button>').join("")+'</div>'+
    '<label><input type="checkbox" id="carbonOnly">只看碳骨架</label></figcaption>'+
    '<div id="moleculeBody" aria-live="polite"></div>'+
    '<div class="molHint">切换正丁烷与异丁烷，比较两种碳骨架。</div></figure>';
}
function initMolecules(){
  let pick=0;
  function render(){
    const parent=db.alkanes[pick], carbon=$("carbonOnly").checked;
    const m=(parent.length-1)/3, n=2*m+2;
    const sub=n=>String(n).replace(/[0-9]/g,d=>"₀₁₂₃₄₅₆₇₈₉"[d]);
    const formula="C"+(m===1?"":sub(m))+"H"+sub(n);
    const atoms=[], degrees=Array(m).fill(0);
    const branched=pick===4;
    if(branched)atoms.push([220,124],[111,124],[329,124],[220,214]);
    else for(let j=0;j<m;j++)atoms.push([220+(j-(m-1)/2)*84,124]);
    const offsets=atoms.map(([x,y],i)=>{
      const delta=branched?
        [[[0,-79]],[[0,-73],[-75,0],[0,73]],[[0,-73],[75,0],[0,73]],[[-69,15],[0,72],[69,15]]][i]:
        [[0,-79],[0,79],...(i===0?[[-67,0]]:[]),...(i===m-1?[[67,0]]:[])];
      return delta.map(([u,v])=>[x+u,y+v]);
    });
    const bonds=parent.map((a,j)=>{
      const b=j+1;
      if(b<m){degrees[a]++;degrees[b]++;}
      else if(carbon)return "";
      else atoms.push(offsets[a].shift());
      const [x,y]=atoms[a],[u,v]=atoms[b];
      return '<path class="'+(b<m?"cc":"ch")+'" d="M'+x+" "+y+"L"+u+" "+v+'"/>';
    }).join("");
    const nodes=atoms.map(([x,y],i)=>{
      const c=i<m;
      return '<g class="'+(c?"carbon":"hydrogen")+'" transform="translate('+x+" "+y+')">'+
        '<circle r="'+(c?22:17)+'"/><text>'+(c?"C":"H")+'</text></g>';
    }).join("");
    const label=molecules[pick]+"　"+formula;
    $("moleculeBody").innerHTML='<svg viewBox="0 0 440 '+(branched?328:248)+'" role="img" aria-label="'+
      label+(carbon?"　碳骨架":"")+'">'+bonds+nodes+'</svg><div><strong>'+molecules[pick]+'　C'+(m===1?'':'<sub>'+m+'</sub>')+'H<sub>'+n+'</sub></strong>'+
      '<span>碳原子在碳骨架中的度</span><b>'+degrees.sort((a,b)=>b-a).join("，")+'</b></div>';
    $("molecule").querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",+b.dataset.mol===pick));
  }
  $("molecule").querySelectorAll("button").forEach(b=>b.onclick=()=>{pick=+b.dataset.mol;render();});
  $("carbonOnly").onchange=render;
  render();
}
const mstModes = {"ex-2.4":["book","prim"],"problem-2.4.1":["left","prim"],
  "problem-2.4.3":["left","kruskal"],"thm-2.4":["book","prim"],
  "def-2.4-p110-1":["book","prim"],"def-2.4-p113-1":["book","kruskal"]};
const mstPlots={
  book:[[25,153],[155,28],[155,278],[238,153],[365,153],[365,28],[365,278]],
  left:[[25,153],[111,28],[111,278],[195,153],[279,28],[365,153],[279,278]],
  right:[[25,153],[155,28],[155,278],[365,28],[365,153],[365,278]]
};
const mstVertex=i=>"x"+"₀₁₂₃₄₅₆"[i];
function mstPanel(){
  return '<figure id="mstPanel"><div class="mstControls">'+
    '<select id="mstGraph" aria-label="选图"><option value="book">例 2.4</option>'+
    '<option value="left">习题左图</option><option value="right">习题右图</option></select>'+
    '<select id="mstMethod" aria-label="算法"><option value="prim">Prim</option><option value="kruskal">Kruskal</option></select>'+
    '<select id="mstRoot" aria-label="起点"></select>'+
    '<select id="mstOrder" aria-label="同权边次序"><option value="0">同权边正序</option><option value="1">同权边逆序</option></select></div>'+
    '<div class="mstWork"><div id="mstPlot"></div><div id="mstInfo" aria-live="polite"></div></div>'+
    '<div class="mstSteps"><button id="mstPrev">上一步</button><div id="mstSteps"></div><button id="mstNext">下一步</button></div>'+
    '<figcaption>粗线表示已选边，棕色标出本步新选的边。切换算法或起点可比较选边顺序。两种次序只改变同权边的先后。</figcaption></figure>';
}
function initMst(mode){
  const graph=$("mstGraph"),method=$("mstMethod"),root=$("mstRoot"),order=$("mstOrder");
  [graph.value,method.value]=mode;
  let step=1;
  function draw(){
    const key=graph.value,d=db.mst[key],pts=mstPlots[key],n=pts.length;
    const r=+root.value,run=d.runs[+order.value],prim=method.value==="prim";
    root.hidden=!prim;
    order.hidden=key==="book";
    const steps=prim?run.prim[r].steps:run.kruskal;
    const active=steps.slice(0,step),last=active.at(-1),reached=new Set(prim?[r]:[]);
    let comp=pts.map((_,i)=>i);
    for(const i of active){
      const [u,v]=d.edges[i],a=comp[u],b=comp[v];
      comp=comp.map(c=>c===a?b:c);
      reached.add(u);reached.add(v);
    }
    const edgeName=i=>d.edges[i].map(mstVertex).join("−");
    const paths=[],weights=[];
    for(const i of [...d.edges.keys()].sort((a,b)=>active.indexOf(a)-active.indexOf(b))){
      const [u,v]=d.edges[i],[x,y]=pts[u],[a,b]=pts[v];
      const offset=key==="book"?({2:.68,8:.68,10:.78,11:.78}[i]??.5):.5;
      const cls=i===last?"chosen latest":active.includes(i)?"chosen":"unused";
      const title=edgeName(i)+"　边权 "+d.cost[i];
      paths.push('<path data-mst-edge="'+i+'" class="'+cls+'" d="M'+x+' '+y+'L'+a+' '+b+'"><title>'+title+'</title></path>');
      weights.push('<g class="'+cls+'" transform="translate('+(x+(a-x)*offset)+' '+(y+(b-y)*offset)+')">'+
        '<rect x="-15" y="-13" width="30" height="26" rx="5"/><text>'+d.cost[i]+'</text></g>');
    }
    const nodes=pts.map(([x,y],i)=>'<g class="vertex '+(reached.has(i)?"inTree":"")+
      '" transform="translate('+x+' '+y+')"><circle r="19"/><text>'+mstVertex(i)+'</text></g>');
    $("mstPlot").innerHTML='<svg viewBox="0 0 390 306" role="img" aria-label="'+method.selectedOptions[0].text+
      ' · 第 '+step+' 步">'+[...paths,...weights,...nodes].join("")+'</svg>';
    const values=prim?run.prim[r].labels[step].map((v,i)=>
      '<span class="'+(reached.has(i)?"fixed":"")+'">'+mstVertex(i)+' <b>'+(v??"∞")+'</b></span>'):
      [...new Set(comp)].map(k=>'<span>{'+pts.map((_,i)=>i).filter(i=>comp[i]===k).map(mstVertex).join(", ")+'}</span>');
    $("mstInfo").innerHTML='<small>'+(step===n-1?"最小树的权和":"已选边的权和")+'</small><strong id="mstSum">'+
      active.reduce((s,i)=>s+d.cost[i],0)+'</strong><div class="mstNew">'+
      (step?'新选边　<b>'+edgeName(last)+'</b>　+'+d.cost[last]:'初始')+'</div><small>'+
      (prim?'顶点标号':'连通分支')+'</small><div id="mstValues" class="'+(prim?'labels':'components')+'">'+values.join("")+'</div>';
    $("mstPrev").disabled=step===0;
    $("mstNext").disabled=step===n-1;
    $("mstSteps").innerHTML=pts.map((_,i)=>'<button data-mst-step="'+i+'" aria-pressed="'+(i===step)+
      '" aria-label="'+(i?'第 '+i+' 步':'初始')+'">'+i+'</button>').join("");
    $("mstSteps").querySelectorAll("button").forEach(b=>b.onclick=()=>{step=+b.dataset.mstStep;draw();
      $("mstSteps").children[step].focus({preventScroll:true});});
  }
  function choose(){
    root.innerHTML=mstPlots[graph.value].map((_,i)=>'<option value="'+i+'">起点 '+mstVertex(i)+'</option>').join("");
    step=Math.min(step,mstPlots[graph.value].length-1);
    draw();
  }
  $("mstPrev").onclick=()=>{step--;draw();};
  $("mstNext").onclick=()=>{step++;draw();};
  graph.onchange=choose;
  method.onchange=root.onchange=order.onchange=draw;
  choose();
}
const crossingModes=["k5","k6","k33","k44","k223"],sheetModes=["first10","second10","fan"];
const fragmentModes=["fragment","augmented","tutte"],taitModes=["tutte","grinberg","prism"];
function initRims(modes,id){
  const tabs=$("gridTabs"),plot=$("gridPlot"),picks=$("gridPicks"),stat=$("gridStat");
  const names={grinberg:"Grinberg 图",tutte:"Tutte 图",fragment:"Tutte 子图",augmented:"H = G + xy",prism:"38 阶图"};
  let mode=modes[0];
  tabs.innerHTML=modes.map(k=>'<button data-mode="'+k+'">'+names[k]+'</button>').join("");
  tabs.querySelectorAll("button").forEach(b=>b.onclick=()=>{mode=b.dataset.mode;draw();});
  function draw(){
    tabs.querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",String(mode===b.dataset.mode)));
    const {points,edges,rims}=db.grids[mode],n=points.length,small=n<30;
    const label=v=>{
      if(small)return ({0:"z",4:"y",6:"x",8:"z₁",1:"z₂"})[v]||String(v+1);
      if(mode==="tutte"&&v===45)return "u";
      if(mode!=="grinberg"&&v<(mode==="prism"?30:45)&&[0,4,6].includes(v%15))
        return ({0:"z",4:"y",6:"x"})[v%15]+"₁₂₃"[Math.floor(v/15)];
      return String(v+1);
    };
    const lists=rims.map(r=>r.map(([e,v])=>v));
    const areas=lists.map(vs=>Math.abs(vs.reduce((a,v,i)=>{
      const [x,y]=points[v],[s,t]=points[vs[(i+1)%vs.length]];
      return a+x*t-y*s;
    },0)));
    const ext=areas.indexOf(Math.max(...areas));
    const scale=i=>{
      const a=points.map(p=>p[i]),m=Math.min(...a);
      return x=>22+476*(x-m)/(Math.max(...a)-m);
    };
    const sx=scale(0),sy=scale(1),xy=points.map(([x,y])=>[sx(x),520-sy(y)]);
    const path=vs=>"M"+vs.map(v=>xy[v]).join("L")+"Z";
    const box="M3 3H517V517H3Z";
    plot.innerHTML='<svg viewBox="0 0 520 520" role="group" aria-label="选择面或顶点" class="rims">'+
      lists.map((vs,j)=>'<path data-face="'+j+'" fill-rule="evenodd" d="'+(j===ext?box:"")+path(vs)+'"/>').join("")+
      edges.map(([a,b],i)=>'<path data-edge="'+i+'" d="M'+xy[a]+"L"+xy[b]+'"/>').join("")+
      xy.map(([x,y],v)=>'<g data-v="'+v+'" tabindex="0" role="button" aria-label="顶点 '+label(v)+
        '" transform="translate('+x+' '+y+')"><circle r="'+(small?14:5)+'"/>'+
        (small?'<text>'+label(v)+'</text>':'<title>'+label(v)+'</title>')+'</g>').join("")+'</svg>';
    const degrees=[...new Set(lists.map(vs=>vs.length))];
    picks.innerHTML='<label>面度 <select id="rimDegree">'+degrees.map(d=>'<option value="'+d+'">'+d+
      "　("+lists.filter(vs=>vs.length===d).length+')</option>').join("")+'</select></label>'+
      '<button id="rimPrev">上一个面</button><button id="rimNext">下一个面</button>'+
      '<select id="rimVertex" aria-label="选择顶点"><option value="">顶点</option>'+
      xy.map((_,v)=>'<option value="'+v+'">'+label(v)+'</option>').join("")+'</select>';
    const degree=$("rimDegree"),vertex=$("rimVertex"),prev=$("rimPrev"),next=$("rimNext");
    let selected=mode==="augmented"?0:ext;
    function select(j,v=null){
      selected=j;const vs=lists[j],d=vs.length;
      const group=lists.map((_,i)=>i).filter(i=>lists[i].length===d),count=group.length,k=group.indexOf(j);
      degree.value=String(d);vertex.value=v===null?"":String(v);
      prev.disabled=next.disabled=count===1;
      prev.onclick=()=>select(group[(k+count-1)%count]);next.onclick=()=>select(group[(k+1)%count]);
      const neighbors=edges.filter(e=>e.includes(v)).map(([a,b])=>a===v?b:a).sort((a,b)=>a-b);
      plot.querySelectorAll("[data-face]").forEach(e=>e.classList.toggle("active",+e.dataset.face===j));
      const mark=new Set(rims[j].map(([a])=>a));
      plot.querySelectorAll("[data-edge]").forEach(e=>e.classList.toggle("on",
        v===null?mark.has(+e.dataset.edge):edges[+e.dataset.edge].includes(v)));
      plot.querySelectorAll("[data-v]").forEach(e=>{
        const i=+e.dataset.v;
        e.classList.toggle("neighbor",v===null?vs.includes(i):neighbors.includes(i));
        e.setAttribute("aria-pressed",String(i===v));
      });
      stat.innerHTML='<div><strong>'+d+' 度面</strong>　'+(j===ext?"外部面　":"")+'第 '+(k+1)+' 个，共 '+count+
        ' 个</div><div>边界　'+[...vs,vs[0]].map(label).join("−")+'</div>'+
        (v===null?"":'<div>顶点 <strong>'+label(v)+'</strong>　邻点　'+neighbors.map(label).join("、")+'</div>');
    }
    plot.querySelectorAll("[data-face]").forEach(e=>e.onclick=()=>select(+e.dataset.face));
    plot.querySelectorAll("[data-v]").forEach(e=>{
      e.onclick=()=>select(selected,+e.dataset.v);
      e.onkeydown=k=>{if(k.key==="Enter"||k.key===" "){k.preventDefault();e.onclick();}};
    });
    degree.onchange=()=>select(lists.findIndex(vs=>vs.length===+degree.value));
    vertex.onchange=()=>select(selected,vertex.value===""?null:+vertex.value);
    $("gridNote").textContent=n+" 个顶点，"+edges.length+" 条边，"+rims.length+" 个面。选择面度，再逐个查看这一类面。选中顶点可查看其邻点。"+
      (mode==="fragment"?"切换到 H，查看添加边 xy 后的各个面。":"");
    if(id==="eq-3.1.13"&&mode==="augmented")selected=1;
    select(selected);
  }
  draw();
}
const dmpSets = {
  "def-3.5-p153-1":"board","def-3.5-p154-1":"board","def-3.5-p154-2":"transfer",
  "def-3.5-p154-3":"theta","def-3.5-p154-4":"theta","text-3.5-figure326":"transfer",
  "thm-3.5.1":"transfer","text-3.5-parts":"board","text-3.5-insert":"board","text-3.5-count":"board",
  "text-3.5-theta":"theta","thm-3.5.2":"theta","ex-3.5.1":"board","ex-3.5.2":"obstruction",
  "problem-3.5.1":"left","problem-3.5.2":"five"
};
function dmpPanel(mode){
  if(mode==="transfer")return '<figure class="viz" id="transferPanel"><div class="vizBar">'+
    '<button id="transferLink">补回 xy</button><button id="transferSwap">交换 u 和 y</button>'+
    '<button id="transferReset">还原</button></div><div id="transferPlot"></div>'+
    '<figcaption id="transferNote" aria-live="polite"></figcaption></figure>';
  const names={board:"例 3.5.1",obstruction:"例 3.5.2",left:"习题 3.5.1（左）",right:"习题 3.5.1（右）",
    five:"K₅",three:"K₃,₃",pet:"Petersen 图",theta:"三个可画面"};
  return '<figure class="viz" id="dmpPanel"><div class="vizBar">'+
    '<select id="dmpSelect" aria-label="选择图">'+Object.entries(names).map(([k,v])=>
      '<option value="'+k+'">'+v+'</option>').join("")+'</select>'+
    '<button id="dmpPrev">上一步</button><select id="dmpStep" aria-label="选择步骤"></select>'+
    '<button id="dmpNext">下一步</button></div><div id="dmpStatus" aria-live="polite"></div>'+
    '<div class="drawingPair" id="dmpPair"><div><b>已画出的子图</b>'+
    '<svg id="dmpFlat" viewBox="0 0 360 360" role="group" aria-label="查看面"></svg></div>'+
    '<div><b>原图与所选分支</b><svg id="dmpGraph" viewBox="0 0 360 360" role="img" aria-label="分支与接触点"></svg></div></div>'+
    '<div class="vizBar"><label>选择分支 <select id="dmpBranch"></select></label>'+
    '<label>查看面 <select id="dmpFace"></select></label></div><div id="dmpPins" aria-live="polite"></div>'+
    '<figcaption>加粗的边属于所选分支，圆圈标出接触点。可切换面，检查哪些接触点在面边界上。</figcaption></figure>';
}
function initTransfer(){
  const {points,edges}=db.dmp.transfer, labels=["z","w","y","u","x"],pt=points.map(([x,y])=>[45+29*x,186-26*y]);
  let swapped=false,linked=false;
  function draw(){
    $("transferLink").disabled=swapped;
    $("transferLink").setAttribute("aria-pressed",String(linked));
    $("transferSwap").setAttribute("aria-pressed",String(swapped));
    const id=i=>swapped&&(i===2||i===3)?5-i:i;
    const link=([x,y],cls)=>'<path class="'+cls+'" d="M'+pt[id(x)]+'L'+pt[id(y)]+'"/>';
    const tri=[1,3,0];
    $("transferPlot").innerHTML='<svg viewBox="0 0 380 372" role="img" aria-label="图 3.26">'+
      (swapped?'<polygon points="'+tri.map(i=>pt[id(i)]).join(" ")+'"/>':"")+
      edges.slice(0,-1).map(e=>link(e,swapped&&e.every(x=>tri.includes(x))?"wall":"")).join("")+
      (swapped?'<path class="detached" d="M'+pt[4]+'Q204 315 '+pt[3]+'"/>':
        link(edges.at(-1),linked?"joined":"detached"))+
      labels.map((l,i)=>'<g transform="translate('+pt[id(i)]+')"><circle r="15"/><text>'+l+'</text></g>').join("")+'</svg>';
    $("transferNote").textContent=swapped?"三角形 zuw 将 x 与 y 隔开，边 xy 无面可画。":
      linked?"补回 xy 后得到 G 的平面表示。":"x 和 y 在同一个面的边界上。虚线表示待添加的边 xy。";
  }
  $("transferLink").onclick=()=>{linked=!linked;draw();};
  $("transferSwap").onclick=()=>{swapped=!swapped;linked=false;draw();};
  $("transferReset").onclick=()=>{swapped=linked=false;draw();};
  draw();
}
function initDmp(mode){
  const pick=$("dmpSelect"),step=$("dmpStep"),branch=$("dmpBranch"),face=$("dmpFace"),flat=$("dmpFlat");
  const edge=([a,b])=>Math.min(a,b)+"-"+Math.max(a,b);
  const list=vs=>vs.map(i=>i+1).join("、"),route=vs=>vs.map(i=>i+1).join("−");
  let d,s,pt,original,out;
  function source(key,n){
    const circle=(i,k,r=144,a=-Math.PI/2)=>[180+r*Math.cos(a+i*2*Math.PI/k),180+r*Math.sin(a+i*2*Math.PI/k)];
    if(key==="board"||key==="obstruction")return [[241,36],[330,92],[330,253],[241,322],[119,322],[30,253],[30,92],[119,36]];
    if(key==="right")return [[100,37],[260,37],[329,125],[329,235],[260,323],[100,323],[31,235],[31,125]];
    if(key==="three")return [[54,51],[54,180],[54,309],[306,51],[306,180],[306,309]];
    if(key==="theta")return [[36,180],[180,39],[324,180],[180,321],[161,138]];
    return Array.from({length:n},(_,i)=>key==="pet"?circle(i%5,5,i<5?148:77):
      circle(i,n,147,key==="left"?-2*Math.PI/3:-Math.PI/2));
  }
  function load(){
    d=db.dmp[pick.value];
    step.innerHTML=d.history.map((_,i)=>'<option value="'+i+'">第 '+(i+1)+' 步</option>').join("");
    original=source(pick.value,d.points.length);
    const fit=i=>{
      const a=d.points.map(p=>p[i]),min=Math.min(...a);
      return x=>30+300*(x-min)/(Math.max(...a)-min);
    };
    const sx=fit(0),sy=fit(1);
    pt=d.points.map(([x,y])=>[sx(x),sy(y)]);
    setStep(pick.value==="theta"?1:0);
  }
  function setStep(i){
    step.value=String(i);s=d.history[i];
    $("dmpPrev").disabled=i===0;$("dmpNext").disabled=i===d.moves.length;
    const next=d.moves[i],stuck=s.branches.some(b=>!b.places.length);
    const message=next?"下一条路　"+route(next[0]):stuck?"图中有分支无面可画。":
      s.left.length?"可画面　"+s.branches[0].places.length:"所有边均已画出。";
    $("dmpStatus").innerHTML='<strong>'+message+'</strong><span>已画 '+(d.edges.length-s.left.length)+
      ' / '+d.edges.length+' 条边　·　'+s.faces.length+' 个面</span>';
    const idx=next?s.branches.findIndex(b=>b.edges.some(e=>edge(e)===edge(next[0]))):
      s.branches.findIndex(b=>b.places.length===0);
    branch.innerHTML=s.branches.length?s.branches.map((b,j)=>'<option value="'+j+'">B'+(j+1)+
      '　'+b.edges.length+' 条边 · '+(b.places.length?b.places.length+' 个面':'无面可画')+'</option>').join(""):
      '<option>图已画完</option>';
    branch.disabled=!s.branches.length;branch.selectedIndex=Math.max(0,idx);
    out=s.faces.findIndex(r=>r.reduce((sum,v,k)=>{
      const [x,y]=pt[v],[a,b]=pt[r[(k+1)%r.length]];
      return sum+x*b-y*a;
    },0)>0);
    face.innerHTML=s.faces.map((_,j)=>'<option value="'+j+'">f'+(j+1)+(j===out?'（外部面）':'')+'</option>').join("");
    chooseBranch();
  }
  function chooseBranch(){
    const b=s.branches[branch.selectedIndex],needed=d.moves[+step.value]?.[1];
    face.value=String(b?.places.includes(needed)?needed:(b?.places[0]??0));
    paint();
  }
  function paint(){
    const j=+face.value,f=s.faces[j],b=s.branches[branch.selectedIndex],pins=b?.pins??[];
    const lit=new Set((b?.edges??[]).map(edge)),pending=new Set(s.left.map(edge));
    const rim=new Set(f.map((x,i)=>edge([x,f[(i+1)%f.length]])));
    const nodes=new Set(s.faces.flat());
    const vertices=(points,visible)=>points.map((p,v)=>!visible(v)?"":'<g data-v="'+v+'" class="'+
      (pins.includes(v)?'pin':"")+'" transform="translate('+p+')"><circle r="13"/><text>'+(v+1)+'</text></g>').join("");
    const line=(points,e,cls)=>'<path class="'+cls+'" d="M'+points[e[0]]+'L'+points[e[1]]+'"/>';
    flat.innerHTML=s.faces.map((a,i)=>'<path data-face="'+i+'" class="'+(i===j?'chosen':'')+'" fill-rule="evenodd" d="'+
      (i===out?"M3 3H357V357H3Z":"")+"M"+a.map(v=>pt[v]).join("L")+'Z"/>').join("")+
      d.edges.filter(e=>!pending.has(edge(e))).map(e=>line(pt,e,rim.has(edge(e))?"boundary":"wire")).join("")+
      vertices(pt,v=>nodes.has(v));
    flat.querySelectorAll("[data-face]").forEach(t=>t.onclick=()=>{face.value=t.dataset.face;paint();});
    $("dmpGraph").innerHTML=d.edges.filter(e=>!lit.has(edge(e))).map(e=>line(original,e,pending.has(edge(e))?"rest":"wire")).join("")+
      (b?.edges??[]).map(e=>line(original,e,"highlight")).join("")+vertices(original,()=>true);
    const missing=pins.filter(v=>!f.includes(v));
    $("dmpPins").innerHTML=(b?'<div>接触点　'+list(pins)+'　·　可画面　<strong>'+
      (b.places.length?b.places.map(i=>"f"+(i+1)).join("、"):"∅")+'</strong></div>':"")+
      '<div>面边界　'+route([...f,f[0]])+'</div>'+
      (missing.length?'<div class="dmpMissing">不在面边界上的接触点　'+list(missing)+'</div>':"");
  }
  pick.value=mode;pick.onchange=load;
  step.onchange=()=>setStep(+step.value);branch.onchange=chooseBranch;face.onchange=paint;
  $("dmpPrev").onclick=()=>setStep(+step.value-1);
  $("dmpNext").onclick=()=>setStep(+step.value+1);
  load();
}

const solids={tetrahedron:"正四面体",cube:"立方体",regularOctahedron:"正八面体",
  dodecahedron:"正十二面体",icosahedron:"正二十面体",stretched:"拉长的四面体"};
function solidPanel(){
  return '<figure class="viz" id="solidPanel"><div class="vizBar"><select id="solidChoice" aria-label="空间图形">'+
    Object.entries(solids).map(([k,t])=>'<option value="'+k+'">'+t+'</option>').join("")+
    '</select><label>选择面 <select id="solidFace"></select></label><button id="solidReset" type="button">复位</button></div>'+
    '<div id="solidCount"></div><div class="drawingPair" id="solidPlots"><div><b>空间图形</b>'+
    '<svg id="solidXYZ" role="group" tabindex="0" aria-label="空间图形" viewBox="0 0 320 320"></svg></div>'+
    '<div><b>平图</b><svg id="solidFlat" role="group" aria-label="平图" viewBox="0 0 320 320"></svg></div></div>'+
    '<div class="vizBar"><button type="button" id="changeV">换顶点</button><button type="button" id="changeE">换棱</button>'+
    '<button type="button" id="changeF">换面</button><button type="button" id="lookAt">转到所选面</button></div>'+
    '<div id="solidFlag" aria-live="polite"></div><figcaption>点选平图中的顶点或棱，在空间图形中查看对应位置。拖动空间图形可旋转视角，也可用方向键旋转。</figcaption></figure>';
}
function initSolid(id){
  const pick=$("solidChoice"),face=$("solidFace"),space=$("solidXYZ"),flat=$("solidFlat");
  const phi=(1+Math.sqrt(5))/2,minus=(a,b)=>a.map((x,i)=>x-b[i]);
  const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0),unit=a=>a.map(v=>v/Math.hypot(...a));
  const cross=([x,y,z],[u,v,w])=>[y*w-z*v,z*u-x*w,x*v-y*u];
  const pos=([x,y])=>x.toFixed(2)+","+y.toFixed(2);
  const label=(k,i)=>k+String(i).replace(/\d/g,m=>"₀₁₂₃₄₅₆₇₈₉"[m]);
  let coords,xy,normals,edges,rims,outer,edgeFaces,f,e,v,yaw,pitch,drag=null;
  function rotate([x,y,z]){
    const a=x*Math.cos(yaw)+z*Math.sin(yaw),c=z*Math.cos(yaw)-x*Math.sin(yaw);
    return [a,y*Math.cos(pitch)-c*Math.sin(pitch),y*Math.sin(pitch)+c*Math.cos(pitch)];
  }
  function path(points,i){return "M"+pos(points[edges[i][0]])+"L"+pos(points[edges[i][1]]);}
  function border(points,j){return rims[j].map(([,x],i)=>(i?"L":"M")+pos(points[x])).join("")+"Z";}
  function drawSpace(){
    const pts=coords.map(rotate).map(([x,y])=>[160+139*x,160-139*y]),ns=normals.map(rotate);
    const visible=i=>edgeFaces[i].some(j=>ns[j][2]>1e-7);
    let svg=ns.map(([x,y,z],j)=>{
      if(z<=1e-7)return "";
      const light=Math.max(0,-.32*x+.57*y+.72*z);
      return '<path data-plane="'+j+'" d="'+border(pts,j)+'" fill="var(--surface)"/>'+
        '<path data-plane="'+j+'" d="'+border(pts,j)+'" fill="var(--accent)" fill-opacity="'+
        (j===f ? .63 : .09+.27*(1-light))+'"/>';
    }).join("");
    const lined=edges.map((_,i)=>i).sort((a,b)=>Number(visible(a))-Number(visible(b)));
    for(const i of lined)svg+='<path class="wire'+(visible(i)?'':' hiddenWire')+'" d="'+path(pts,i)+'"/>';
    for(const [i] of rims[f])svg+='<path class="rim'+(visible(i)?'':' hiddenWire')+'" d="'+path(pts,i)+'"/>';
    svg+='<path class="selectedRod'+(visible(e)?'':' hiddenWire')+'" d="'+path(pts,e)+'"/>';
    const [x,y]=pts[v];
    const dx=x>254?-17:17,dy=y<45?19:-15;
    space.innerHTML=svg+'<circle class="markedVertex" cx="'+x+'" cy="'+y+'" r="6"/>'+
      '<text class="pinNumber" x="'+(x+dx)+'" y="'+(y+dy)+'">'+v+'</text>';
  }
  function look(tilt=0){
    const [x,y,z]=normals[f];
    yaw=Math.atan2(-x,z)+tilt;pitch=Math.atan2(y,Math.hypot(x,z))-tilt*.74;
    drawSpace();
  }
  function draw(){
    const active=flat.contains(document.activeElement)?document.activeElement.id:null;
    face.value=String(f);
    const chosen=new Set(rims[f].map(([i])=>i)),sites=new Set(rims[f].map(([,x])=>x));
    const focus=f===outer?"M2 2H318V318H2Z":"";
    const svg='<path class="faceArea" fill-rule="evenodd" d="'+focus+border(xy,f)+'"/>'+
      edges.map((_,i)=>'<g id="flatE'+i+'" role="button" aria-label="'+label("e",i)+'" tabindex="0" '+
        'data-rod="'+i+'" aria-pressed="'+(e===i)+'"><path class="wire '+(i===e?'selectedRod':chosen.has(i)?'rim':'')+
        '" d="'+path(xy,i)+'"/><path class="hit" d="'+path(xy,i)+'"/></g>').join("")+
      xy.map(([x,y],i)=>'<g transform="translate('+x+' '+y+')" tabindex="0" role="button" id="flatV'+i+
        '" data-corner="'+i+'" class="corner'+(sites.has(i)?' active':'')+'" aria-label="顶点 '+i+
        '" aria-pressed="'+(i===v)+'"><circle r="8.7"/><text y=".5">'+i+'</text></g>').join("");
    flat.innerHTML=svg;
    flat.querySelectorAll("g").forEach(g=>{
      g.onclick=()=>{
        if(g.hasAttribute("data-rod")){
          e=+g.dataset.rod;
          if(!edgeFaces[e].includes(f))f=edgeFaces[e][0];
          if(!edges[e].includes(v))v=edges[e][0];
        }else{
          v=+g.dataset.corner;
          if(!sites.has(v))f=rims.findIndex(r=>r.some(t=>t[1]===v));
          if(!edges[e].includes(v))e=rims[f].find(([j])=>edges[j].includes(v))[0];
        }
        draw();look(.36);
      };
      g.onkeydown=k=>{if(k.key==="Enter"||k.key===" "){k.preventDefault();g.onclick();}};
    });
    if(active)$(active).focus({preventScroll:true});
    const r=rims[f].map(t=>t[1]),[a,b]=edges[e];
    $("solidFlag").textContent="顶点 "+v+"　·　"+label("e",e)+" ("+a+", "+b+")　·　"+label("f",f)+
      (f===outer?"（外部面）":"")+"　("+r.concat(r[0]).join(", ")+")";
    drawSpace();
  }
  function choose(j){
    f=j;
    if(!edgeFaces[e]?.includes(f))e=rims[f][0][0];
    if(!edges[e].includes(v))v=edges[e][0];
    draw();
  }
  function load(){
    const stretch=pick.value==="stretched",data=db.grids[stretch?"tetrahedron":pick.value];
    ({edges,rims}=data);
    const raw=data.xyz.map(row=>row.map(([a,b],j)=>(a+b*phi)*(stretch&&j===2?2:1)));
    coords=raw.map(unit);
    normals=rims.map(r=>{
      const [p,q,t]=r.map(([,x])=>coords[x]);
      const n=unit(cross(minus(q,p),minus(t,p)));
      return dot(n,p)>0?n:n.map(x=>-x);
    });
    edgeFaces=edges.map((_,i)=>rims.map((_,j)=>j).filter(j=>rims[j].some(s=>s[0]===i)));
    const bounds=[0,1].map(j=>{const a=data.points.map(p=>p[j]);return [Math.min(...a),Math.max(...a)]});
    const scale=279/Math.max(...bounds.map(([a,b])=>b-a));
    xy=data.points.map(p=>p.map((x,i)=>160+(x-(bounds[i][0]+bounds[i][1])/2)*scale*(i?-1:1)));
    const areas=rims.map(r=>Math.abs(r.reduce((a,[,x],i)=>{
      const y=r[(i+1)%r.length][1];
      return a+xy[x][0]*xy[y][1]-xy[x][1]*xy[y][0];
    },0)));
    outer=areas.indexOf(Math.max(...areas));
    face.innerHTML=rims.map((_,i)=>'<option value="'+i+'">'+label("f",i)+(i===outer?"（外部面）":"")+'</option>').join("");
    $("solidCount").innerHTML="<span>V = "+xy.length+"　E = "+edges.length+"　F = "+rims.length+"</span>"+
      "<span>面度 "+rims[0].length+"　顶点度 "+edgeFaces.length*2/xy.length+"</span>"+
      (stretch?"<div>棱长的平方有两个取值，分别为 8 和 20。</div>":"");
    e=-1;v=-1;choose(outer===0?1:0);look(.38);
  }
  pick.value=id==="text-3.4-literal"?"stretched":id==="eq-3.4.8"?"icosahedron":"dodecahedron";
  pick.onchange=load;
  face.onchange=()=>{choose(+face.value);look(.35)};
  $("changeV").onclick=()=>{v=edges[e].find(x=>x!==v);draw()};
  $("changeE").onclick=()=>{e=rims[f].find(([i])=>i!==e&&edges[i].includes(v))[0];draw()};
  $("changeF").onclick=()=>{choose(edgeFaces[e].find(j=>j!==f));look(.35)};
  $("lookAt").onclick=()=>look();
  $("solidReset").onclick=load;
  space.onpointerdown=k=>{
    if(drag||k.button!==0)return;
    drag={id:k.pointerId,x:k.clientX,y:k.clientY,yaw,pitch,face:k.target.getAttribute("data-plane")};
    space.setPointerCapture(k.pointerId);
  };
  space.onpointermove=k=>{
    if(drag?.id!==k.pointerId)return;
    yaw=drag.yaw+(k.clientX-drag.x)*.013;
    pitch=drag.pitch+(k.clientY-drag.y)*.013;
    drawSpace();
  };
  space.onpointerup=k=>{
    if(drag?.id!==k.pointerId)return;
    if(drag.face!==null&&Math.hypot(k.clientX-drag.x,k.clientY-drag.y)<5)choose(+drag.face);
    drag=null;
  };
  space.onlostpointercapture=space.onpointercancel=()=>{drag=null};
  space.onkeydown=k=>{
    if(k.metaKey||k.ctrlKey||k.altKey)return;
    const change={ArrowRight:[1,0],ArrowLeft:[-1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[k.key];
    if(!change)return;
    k.preventDefault();yaw+=change[0]*.18;pitch+=change[1]*.18;drawSpace();
  };
  load();
}
function prismPanel(){
  return '<figure class="viz" id="prismPanel"><div class="vizBar"><button id="permPrev" type="button">上一个</button>'+
    '<label>五边形的置换 <select id="permPick"></select></label><button id="permNext" type="button">下一个</button></div>'+
    '<div id="permExamples" class="vizBar"><button type="button" data-key="03142">Petersen 图</button>'+
    '<button type="button" data-key="12340">旋转</button><button type="button" data-key="04321">反射</button></div>'+
    '<div class="drawingPair" id="permPlots"></div><div class="vizBar"><label>选择第一份五边形中的边 '+
    '<select id="permSide"></select></label></div><div id="permState" aria-live="polite"></div>'+
    '<figcaption>点选外圈上的边，可查看它的两个端点在内圈中的对应位置。</figcaption></figure>';
}
function initPrism(){
  const table=db.duals.permutations.slice().sort(([a],[b])=>a.join("").localeCompare(b.join("")));
  const range=[0,1,2,3,4],select=$("permPick"),edge=$("permSide");
  const key=a=>a.join("");
  const position=(x,r)=>[160+r*Math.sin(2*Math.PI*x/5),166-r*Math.cos(2*Math.PI*x/5)];
  const arc=(i,j)=>{const each=[];for(let t=(i+1)%5;t!==j;t=(t+1)%5)each.push(5+t);return each};
  const label=i=>String(i%5)+(i>=5?"′":"");
  const title=(title,plot)=>'<div><b>'+title+'</b><svg role="group" aria-label="'+title+
    '" viewBox="0 0 320 320">'+plot+'</svg></div>';
  select.innerHTML=table.map(([a],i)=>'<option value="'+i+'">'+a.join("　")+'</option>').join("");
  edge.innerHTML=range.map(i=>'<option value="'+i+'">'+i+' − '+(i+1)%5+'</option>').join("");
  function draw(reset){
    const [p,bad]=table[+select.value];
    if(reset)edge.value=String(bad[0]??0);
    const a=+edge.value,b=(a+1)%5,u=p[a],v=p[b],fail=bad.includes(a);
    const groups=fail?[[a,b],arc(u,v),arc(v,u),[5+u],[5+v],range.filter(x=>x!==a&&x!==b)]:[[a,b,5+v,5+u]];
    const group=x=>groups.findIndex(g=>g.includes(x));
    const xy=range.map(i=>position(i,139)).concat(range.map(i=>position(p.indexOf(i),70)));
    const drawEdge=(i,j,outer=false)=>{
      const mark=group(i)===group(j)&&group(i)!==-1;
      const path="M"+xy[i].join(",")+"L"+xy[j].join(",");
      const line='<path class="strand'+(mark?' heavy g'+group(i):'')+'" d="'+path+'"/>';
      if(!outer)return line;
      return '<g role="button" data-rim="'+i+'" tabindex="0" aria-label="'+i+' − '+j+
        '" aria-pressed="'+(i===a)+'">'+line+'<path class="target" d="'+path+'"/></g>';
    };
    const dot=(i,[x,y])=>'<g transform="translate('+x+','+y+')" class="ball g'+group(i)+
      '"><circle r="16"/><text>'+label(i)+'</text></g>';
    let plot=range.map(i=>drawEdge(i,5+p[i])+drawEdge(i+5,5+(i+1)%5)).join("");
    plot+=range.map(i=>drawEdge(i,(i+1)%5,true)).join("")+xy.map((q,i)=>dot(i,q)).join("");
    let result="";
    if(fail){
      const pt=i=>[i<3?52:268,55+105*(i%3)];
      for(let i=0;i<3;i++)for(let j=3;j<6;j++){
        result+='<path class="minorEdge" d="M'+pt(i).join(",")+(i===1&&j===4?"Q160,210 ":"L")+pt(j).join(",")+'"/>';
      }
      result+=groups.map((g,i)=>'<g class="cluster g'+i+'" transform="translate('+pt(i).join(",")+
        ')"><rect x="-48" y="-22" width="96" height="44" rx="15"/><text>'+g.map(label).join("  ")+'</text></g>').join("");
    }else{
      result='<path class="strand heavy g0" d="M57,57 H263 V263 H57 Z"/>'+
        groups[0].map((x,i)=>dot(x,[i===1||i===2?263:57,i>1?263:57])).join("");
    }
    $("permPlots").innerHTML=title("两份五边形及连接边",plot)+title(fail?"K₃,₃ 小图":"四边形",result);
    $("permState").innerHTML='<b>'+(bad.length?"非平面图":"平面图")+'</b>　'+a+' − '+b+'　→　'+label(5+u)+'、'+
      label(5+v)+'<br>'+(fail?"这两个顶点在第二份中的对应顶点不相邻。收缩同色的连通子图并删去多余的边，即可得到 K₃,₃ 小图。":
      "第一份中相邻两点在第二份中的对应顶点也相邻，四条加粗的边构成四边形。");
    for(const q of $("permExamples").querySelectorAll("button"))q.setAttribute("aria-pressed",q.dataset.key===key(p));
    for(const g of $("permPlots").querySelectorAll("[data-rim]")){
      g.onclick=()=>{edge.value=g.dataset.rim;draw(false)};
      g.onkeydown=e=>{if(e.key===" "||e.key==="Enter"){e.preventDefault();g.onclick();
        $("permPlots").querySelector('[data-rim="'+edge.value+'"]').focus({preventScroll:true})}};
    }
  }
  function go(i){select.value=String((i+table.length)%table.length);draw(true)}
  for(const q of $("permExamples").querySelectorAll("button"))
    q.onclick=()=>go(table.findIndex(([p])=>key(p)===q.dataset.key));
  $("permPrev").onclick=()=>go(+select.value-1);
  $("permNext").onclick=()=>go(+select.value+1);
  select.onchange=()=>draw(true);
  edge.onchange=()=>draw(false);
  $("permExamples").firstElementChild.click();
}
function portsPanel(){
  return '<figure class="viz" id="portsPanel"><div class="vizBar"><label>四条边的分配 <select id="portsPick">'+
    db.duals.split.map(({left,right},i)=>'<option value="'+i+'">'+right.slice(1).map(x=>x-1).join("、")+' ｜ '+
      left.slice(1).map(x=>x-1).join("、")+'</option>').join("")+'</select></label>'+
    '<button type="button" id="portsToggle"></button></div><div class="drawingPair" id="portsPlots"></div>'+
    '<div id="portsState" aria-live="polite"></div><figcaption>四个编号顶点分别代表一个连通子图。虚线表示删去的两条边，剩余九条实线构成 K₃,₃。</figcaption></figure>';
}
function initPorts(){
  let extra=true;
  const name=i=>i<2?"xy"[i]:String(i-1);
  function render(){
    const {edges,left,right}=db.duals.split[+$("portsPick").value];
    const draw=after=>{
      const pts=[];
      left.forEach((v,i)=>pts[v]=after?[42,26+i*98]:[[82,26],[241,100],[241,220]][i]);
      right.forEach((v,i)=>pts[v]=after?[278,26+i*98]:[[238,26],[79,100],[79,220]][i]);
      const paths=edges.map(([a,b],i)=>{
        const kept=left.includes(a)!==left.includes(b);
        if(!kept&&(after||!extra))return "";
        const bend=after&&(a===left[1]&&b===right[1]||b===left[1]&&a===right[1]);
        const path="M"+pts[a].join(",")+(bend?"Q160,165 ":"L")+pts[b].join(",");
        return '<path data-edge="'+i+'" class="'+(kept?"kept":"dropped")+'" d="'+path+'"/>';
      }).join("");
      const dots=pts.map(([x,y],i)=>'<g class="branchDot'+(left.includes(i)?' mark':'')+'" transform="translate('+x+' '+y+
        ')"><circle r="18"/><text y="0">'+name(i)+'</text></g>').join("");
      const title=after?"保留两部之间的边":"还原边 xy 后";
      return '<div><b>'+title+'</b><svg role="img" aria-label="'+title+'" viewBox="0 0 320 250">'+paths+dots+'</svg></div>';
    };
    $("portsPlots").innerHTML=draw(false)+draw(true);
    $("portsState").textContent="两部的顶点集　{"+left.map(name).join(", ")+"} 和 {"+right.map(name).join(", ")+"}";
    $("portsToggle").textContent=extra?"隐藏两部内的边":"显示两部内的边";
  }
  $("portsPick").onchange=render;
  $("portsToggle").onclick=()=>{extra=!extra;render()};
  render();
}
const dualViews={
  "text-3.3-draw":322,"text-3.3-figure322":322,"def-3.3-p146-1":322,"eq-3.3.1":322,
  "text-3.3-figure323":323,"text-3.3-figure324":324,"text-3.3-four":324,
  "thm-3.3.1":324,"def-3.3-p148-1":324,"thm-3.3.2":324,"problem-3.3.1":324,
  "def-3.3-p150-1":1,"def-3.3-p150-2":1,"problem-3.3.7":1
};
function dualPanel(view){
  const wheel=view===1, cycle=view===324;
  return '<figure class="viz" id="dualPanel"><div class="vizBar">'+
    (wheel?'<label>轮的阶 <select id="wheelOrder">'+Array.from({length:9},(_,i)=>'<option>'+ (i+4)+'</option>').join("")+'</select></label>':
      view===323?["图 3.23(a)","图 3.23(b)"].map((s,i)=>'<button type="button" data-mode="'+i+'">'+s+'</button>').join(""):'<b>图 3.'+(view-300)+'</b>')+
    '<label>'+(cycle?"选择圈":"选择边")+' <select id="dualPick"></select></label>'+
    (cycle?'<button type="button" id="dualPrev">上一个圈</button><button type="button" id="dualNext">下一个圈</button>':"")+
    '</div><div class="drawingPair" id="dualPair"></div><div id="dualState" aria-live="polite"></div>'+
    '<figcaption id="dualNote"></figcaption></figure>';
}
function initDual(view){
  const d=db.duals, wheel=view===1, cycle=view===324, modes=$("dualPanel").querySelectorAll("[data-mode]");
  const sub=n=>String(n).replace(/\d/g,j=>"₀₁₂₃₄₅₆₇₈₉"[j]);
  let k=cycle?4:view===322?7:0, second=false, r=5;
  const mark=(i,right)=>(wheel?(i<r?"r":"s")+sub(i%r+1):"e"+sub(i+1))+(right?(cycle?"′":"*"):"");
  const face=i=>"f"+sub(wheel?(i===r?0:i+1):i);
  const vertex=i=>wheel?"v"+sub(i===r?0:i+1):String.fromCharCode(65+i);
  const edgeList=(L,right)=>"{"+L.map(i=>mark(i,right)).join(", ")+"}";
  const options=()=>{const opts=cycle?d.cycles.map((row,i)=>(i+1)+" · "+row.steps.length+" 边"+(i===4?" · 教材所选的圈":"")):
    Array.from({length:wheel?2*r:view===323?10:9},(_,i)=>(wheel?(i<r?"轮缘边 ":"辐条 "):"")+mark(i,false));
    $("dualPick").innerHTML=opts.map((v,i)=>'<option value="'+i+'">'+v+'</option>').join("")};
  function graph(right){
    if(cycle)return right?d.bonds:d.prism;
    if(wheel){
      const range=Array.from({length:r},(_,i)=>i);
      const points=range.map(i=>{const a=2*Math.PI*(i+(right ? .5 : 0))/r;
        return [160+125*Math.sin(a),126-104*Math.cos(a)]}).concat([[160,126]]);
      const spokes=range.map(i=>[r,i]), rim=range.map(i=>[i,(i+1)%r]);
      return {points,edges:right?spokes.concat(range.map(i=>[(i+r-1)%r,i])):rim.concat(spokes)};
    }
    if(view===323)return right?{points:[[27,120],[115,120],[190,120],[280,120],[168,22],[168,222]],
      edges:second?d.rightDual:d.leftDual,curves:{0:[56,25],1:[111,92]}}:(second?d.right:d.left);
    return right?{edges:d.dual322,points:[[69,60],[55,224],[289,73],[182,110],[106,136]],
      curves:{0:[184,4],1:[180,67]}}:{edges:d.fig322,
      points:[[127,46],[259,37],[285,222],[44,182],[154,133],[38,28]],curves:{4:[118,200],5:[86,118]}};
  }
  function draw(right,G,selected,chosen,caption,below){
    const paths=G.edges.map(([a,b],i)=>{
      const [x,y]=G.points[a],[u,v]=G.points[b], c=G.curves?.[i], same=a===b;
      const path="M"+x+","+y+(same?" C-16,60 52,-32 69,60":(c?"Q"+c.join(",")+" ":"L")+u+","+v);
      const lx=same?27:c?(x+u+c[0]*2)/4:(x+u)/2,ly=same?26:c?(y+v+c[1]*2)/4:(y+v)/2;
      return '<g class="stroke" data-edge="'+i+'" role="button" tabindex="0" aria-label="'+mark(i,right)+'" aria-pressed="'+selected.includes(i)+
        '"><path class="ink" d="'+path+'"/><path class="hit" d="'+path+'"/><text x="'+lx+'" y="'+ly+'">'+mark(i,right)+'</text></g>';
    }).join("");
    const nodes=G.points.map(([x,y],i)=>'<g class="branchDot'+(chosen.includes(i)?' mark':'')+'" transform="translate('+x+' '+y+
      ')"><circle r="'+(wheel&&r>8?13:15)+'"/><text y="0">'+(right?face(i):vertex(i))+'</text></g>').join("");
    return '<div><b>'+caption+'</b><svg viewBox="0 0 320 250" role="group" aria-label="'+caption+'">'+paths+nodes+'</svg><span>'+below+'</span></div>';
  }
  function render(){
    modes.forEach((b,i)=>b.setAttribute("aria-pressed",second===!!i));
    $("dualPick").value=String(k);
    const L=graph(false), R=graph(true), row=cycle?d.cycles[k]:null;
    const left=cycle?row.steps.map(p=>p[0]).sort((a,b)=>a-b):[k];
    const right=wheel?[k<r?r+(k+1)%r:k-r]:left;
    const [a,b]=L.edges[left[0]], [u,v]=R.edges[right[0]];
    const degrees=R.points.map((p,i)=>R.edges.flat().filter(j=>i===j).length);
    const inside=cycle?row.shore:[u,v], outside=R.points.map((p,i)=>i).filter(i=>!inside.includes(i));
    const route=cycle?[row.start,...row.steps.map(p=>p[1])]:[a,b];
    $("dualPair").innerHTML=draw(false,L,left,route,wheel?"W"+sub(r+1):"原图 G",cycle?edgeList(left,false):
      mark(k,false)+" = "+vertex(a)+vertex(b))+draw(true,R,right,inside,cycle?"对应的键":wheel?"同构像 W"+sub(r+1)+"*":"对偶图 G*",
      cycle?edgeList(right,true):mark(right[0],true)+" = "+face(u)+face(v));
    $("dualState").textContent=cycle?"第 "+(k+1)+" 个，共 "+d.cycles.length+" 个　"+route.map(vertex).join("→"):
      wheel?mark(k,false)+" ↦ "+mark(right[0],true)+"　"+vertex(a)+" ↦ "+face(a)+"　"+vertex(b)+" ↦ "+face(b):
      "边的两侧　"+face(u)+"、"+face(v)+(u===v?" · 割边对应环":"")+"　面度 "+degrees[u]+"、"+degrees[v];
    $("dualNote").textContent=cycle?"删去键中的边后，顶点集分为 {"+inside.map(face).join(", ")+"} 和 {"+outside.map(face).join(", ")+"} 两部分。点选一条边，可切换到经过它的圈。":
      wheel?"同构将轮心映到外部面，将轮缘顶点映到三角形面。轮缘边 rᵢ 的像是下一条辐条的对偶边，辐条 sᵢ 的像是 rᵢ 的对偶边。":
      view===323?"外部面 "+face(4)+" 的面度为 "+degrees[4]+"。各面的度依次为 "+degrees.join("、")+"。":
      "外部面用 "+face(0)+" 表示。点选任一条边，查看对应的对偶边。割边在面的度中计两次，环在顶点的度中计两次。";
    $("dualPair").querySelectorAll("svg").forEach((svg,j)=>svg.querySelectorAll("[data-edge]").forEach(g=>{
      const i=+g.dataset.edge;
      const pick=()=>{
        if(cycle){do{k=(k+1)%d.cycles.length}while(!d.cycles[k].steps.some(p=>p[0]===i))}
        else k=j&&wheel?(i<r?r+i:(i-1+r)%r):i;
        render();
      };
      g.onclick=pick;
      g.onkeydown=e=>{if(e.key==="Enter"||e.key===" "){
        e.preventDefault();pick();$("dualPair").querySelectorAll("svg")[j].querySelector('[data-edge="'+i+'"]').focus();
      }};
    }));
  }
  modes.forEach((b,i)=>b.onclick=()=>{second=!!i;render()});
  if(cycle){
    $("dualPrev").onclick=()=>{k=(k+d.cycles.length-1)%d.cycles.length;render()};
    $("dualNext").onclick=()=>{k=(k+1)%d.cycles.length;render()};
  }
  if(wheel){$("wheelOrder").value=String(r+1);$("wheelOrder").onchange=e=>{r=+e.target.value-1;k=0;options();render()}}
  $("dualPick").onchange=e=>{k=+e.target.value;render()};
  options();render();
}
const baseViews=new Set(["text-3.2-k4","thm-3.2.2","problem-3.2.4"]);
function basesPanel(){
  return '<figure class="viz" id="basesPanel"><div class="vizBar">'+
    ["支撑树为路","支撑树为星"].map((t,i)=>'<button type="button" data-tree="'+i+'">'+t+'</button>').join("")+
    '<label>选择边 <select id="basePick">'+db.branches.k4.map((e,i)=>'<option value="'+i+'">'+e.join("")+'</option>').join("")+
    '</select></label></div><div id="basePair"><div id="basePlot"></div><div><div id="baseRows"></div>'+
    '<div id="baseCount" aria-live="polite"></div></div></div>'+
    '<figcaption>实线表示树边，虚线表示余边。选择一条边，查看包含它的基本圈。</figcaption></figure>';
}
function initBases(){
  const {bases,k4,k4Points}=db.branches, modes=$("basesPanel").querySelectorAll("[data-tree]");
  const pts=k4Points.map(([x,y])=>[28+39*x,242-36*y]), label=i=>k4[i].join("");
  let state=0, selected=3;
  function render(){
    const {tree,cycles,times}=bases[state];
    modes.forEach((b,i)=>b.setAttribute("aria-pressed",i===state));
    $("basePick").value=String(selected);
    const lines=k4.map(([a,b],i)=>{
      const d="M"+pts[a].join(",")+"L"+pts[b].join(",");
      return '<g data-edge="'+i+'" class="'+(tree.includes(i)?"tree":"chord")+'" role="button" tabindex="0" aria-label="'+label(i)+
        '" aria-pressed="'+(selected===i)+'"><path class="ink" d="'+d+'"/><path class="hit" d="'+d+'"/></g>';
    });
    const nodes=pts.map(([x,y],i)=>'<g class="branchDot'+(k4[selected].includes(i)?' mark':'')+'" transform="translate('+x+' '+y+
      ')"><circle r="20"/><text y="1">'+i+'</text></g>').join("");
    $("basePlot").innerHTML='<svg viewBox="0 0 290 270" role="group" aria-label="K₄">'+lines.join("")+nodes+'</svg>';
    $("basePlot").querySelectorAll("[data-edge]").forEach(g=>{
      const pick=()=>{selected=+g.dataset.edge;render()};
      g.onclick=pick;
      g.onkeydown=e=>{if(e.key==="Enter"||e.key===" "){
        e.preventDefault();pick();$("basePlot").querySelector('[data-edge="'+selected+'"]').focus();
      }};
    });
    $("baseRows").innerHTML='<div><span>余边</span><span>基本圈的边集</span></div>'+cycles.map((c,i)=>c.length?
      '<div class="'+(c.includes(selected)?"on":"")+'"><b>'+label(i)+'</b><span>{'+c.map(j=>j===selected?
        '<strong>'+label(j)+'</strong>':label(j)).join(", ")+'}</span></div>':"").join("");
    $("baseCount").textContent="边 "+label(selected)+" 出现在 "+times[selected]+" 个基本圈中。";
  }
  modes.forEach((b,i)=>b.onclick=()=>{state=i;render()});
  $("basePick").onchange=e=>{selected=+e.target.value;render()};
  render();
}
function sixPanel(){
  return '<figure class="viz" id="sixPanel"><div class="vizBar"><span>选择顶点</span>'+
    db.branches.sixPoints[0].map((_,v)=>'<button data-pick="'+v+'" type="button">'+v+'</button>').join("")+
    '</div><div class="drawingPair" id="sixPlots" aria-live="polite"></div>'+
    '<figcaption>两图的顶点编号相同。选定顶点后，查看它在两图中各有哪些邻点。</figcaption></figure>';
}
function initSix(){
  const {six,sixPoints}=db.branches, picks=$("sixPanel").querySelectorAll("[data-pick]");
  function render(x){
    picks.forEach((b,i)=>b.setAttribute("aria-pressed",i===x));
    $("sixPlots").innerHTML=six.map((edges,i)=>{
      const pt=sixPoints[i], title=i?"补图":"原图";
      const near=edges.filter(e=>e.includes(x)).flat().filter(y=>y!==x).sort((a,b)=>a-b);
      const lines=edges.map(([a,b])=>'<path class="'+(a===x||b===x?"selected":"")+'" d="M'+pt[a].join(",")+"L"+pt[b].join(",")+'"/>').join("");
      const nodes=pt.map(([u,v],j)=>'<g role="button" tabindex="0" aria-label="'+j+'" aria-pressed="'+(j===x)+'" data-pt="'+j+
        '" data-side="'+i+'" class="branchDot'+(j===x?' mark':near.includes(j)?' adjacent':'')+'" transform="translate('+u+' '+v+
        ')"><circle r="19"/><text y="1">'+j+'</text></g>').join("");
      return '<div><strong>'+title+'</strong><svg viewBox="0 0 320 252" role="group" aria-label="'+title+'">'+lines+nodes+
        '</svg><span>邻点　'+near.join("、")+'</span></div>';
    }).join("");
    $("sixPlots").querySelectorAll("[data-pt]").forEach(g=>{
      const pick=()=>render(+g.dataset.pt);
      g.onclick=pick;
      g.onkeydown=e=>{if(e.key===" "||e.key==="Enter"){
        e.preventDefault();const {pt,side}=g.dataset;pick();
        $("sixPlots").querySelector('[data-side="'+side+'"][data-pt="'+pt+'"]').focus();
      }};
    });
  }
  picks.forEach((b,i)=>b.onclick=()=>render(i));
  render(1);
}
const diamondViews=new Set(["text-3.2-diamond","problem-3.2.7"]);
function diamondPanel(){
  return '<figure class="viz" id="diamondPanel"><div class="vizBar">'+
    ["外部面边界","Hamilton 圈"].map((t,i)=>'<button type="button" aria-pressed="'+(i===0)+'" data-mode="'+i+'">'+t+'</button>').join("")+
    '</div><div class="drawingPair" id="diamondPlot"></div><figcaption id="diamondStatus" aria-live="polite"></figcaption></figure>';
}
function initDiamond(){
  const {diamond,diamondPoints,diamondBounds}=db.branches, modes=$("diamondPanel").querySelectorAll("button");
  function render(k){
    modes.forEach((b,i)=>b.setAttribute("aria-pressed",i===k));
    $("diamondPlot").innerHTML=diamondPoints.map((pt,i)=>{
      const ids=diamondBounds[k?0:i], vertices=new Set(ids.flatMap(j=>diamond[j])), title=i?"画法二":"画法一";
      const edges=diamond.map(([a,b],j)=>'<path d="M'+pt[a].join(",")+"L"+pt[b].join(",")+'" class="'+
        (ids.includes(j)?"selected":"")+'"/>').join("");
      const dots=pt.map(([x,y],j)=>'<g class="branchDot'+(vertices.has(j)?' mark':'')+'" transform="translate('+x+' '+y+
        ')"><circle r="18"/><text y="1">'+j+'</text></g>').join("");
      const names=ids.map(j=>diamond[j].join("")).join("、");
      return '<div><strong>'+title+'</strong><svg viewBox="0 0 320 252" role="img" aria-label="'+title+'　'+
        modes[k].textContent+'　'+names+'">'+edges+dots+'</svg><span>'+names+'</span></div>';
    }).join("");
    $("diamondStatus").textContent=k?"两种画法中高亮的四条边构成同一个 Hamilton 圈。":
      "高亮部分为外部面边界。第二种画法的边界不经过顶点 1。";
  }
  modes.forEach((b,i)=>b.onclick=()=>render(i));
  render(0);
}
const bridgeViews=new Set(["text-3.2-figure316","def-3.2-p141-1","def-3.2-p141-2"]);
const minorViews=new Set(["text-3.2-figure319","def-3.2-p143-1"]);
function branchPanel(minor){
  const labels=minor?["原图","删边","收缩","删去孤立点"]:["全部分支","B₁","B₂","B₃","B₄"];
  const caption=minor?"图 3.19　选择一步，查看图的变化。":"图 3.16　虚线表示圈 H。选择一个分支，查看它的边和接触点。";
  return '<figure class="viz" id="branchPanel"><div class="vizBar">'+
    labels.map((t,i)=>'<button type="button" aria-pressed="'+(i===0)+'" data-show="'+i+'">'+t+'</button>').join("")+
    '</div><div id="branchPlot"></div><div id="branchStat" aria-live="polite"></div><figcaption>'+caption+'</figcaption></figure>';
}
function initBranch(minor){
  const d=db.branches, frame=$("branchPlot"), buttons=$("branchPanel").querySelectorAll("[data-show]");
  const sub="₀₁₂₃₄₅₆₇₈₉", name=i=>"x"+sub[i+1];
  const pt=[[42,121],[182,70],[322,121],[322,210],[322,310],[231,365],[133,365],[42,310],[42,210],
    [42,73],[182,22],[322,73],[182,118],[115,143],[249,143],[182,175],[182,241]];
  const pos=[[34,141],[134,141],[234,141],[334,141],[434,141],[84,36],[284,36]];
  function dot([x,y],text,marked){
    return '<g class="branchDot'+(marked?' mark':'')+'" transform="translate('+x+' '+y+')">'+
      '<circle r="'+(text?text.length>2?27:19:7)+'"/>'+(text?'<text y="1">'+text+'</text>':'')+'</g>';
  }
  const line=(p,[a,b],cls)=>'<path class="'+cls+'" d="M'+p[a].join(',')+'L'+p[b].join(',')+'"/>';
  function branches(i){
    const part=k=>d.edges.filter((_,e)=>d.labels[e]===k);
    const bits=[1,2,3,4], p=d.pins[i-1]||[], inside=part(i).flat();
    frame.innerHTML='<svg viewBox="0 0 364 392" role="group" aria-label="图 3.16">'+
      part(0).map(e=>line(pt,e,"ring")).join("")+
      bits.map(k=>'<g class="unit'+(i&&i!==k?' muted':'')+'" role="button" tabindex="0" aria-label="B'+sub[k]+
        '" aria-pressed="'+(i===k)+'" data-branch="'+k+'">'+
        part(k).map(e=>line(pt,e,"segment")+line(pt,e,"grab")).join("")+'</g>').join("")+
      pt.map((v,j)=>dot(v,j<9?name(j):"",j<9?p.includes(j):i&&inside.includes(j))).join("")+'</svg>';
    frame.querySelectorAll("[data-branch]").forEach(g=>{
      const toggle=()=>show(i===+g.dataset.branch?0:+g.dataset.branch);
      g.onclick=toggle;
      g.onkeydown=e=>{if(e.key==="Enter"||e.key===" "){
        e.preventDefault();const k=g.dataset.branch;toggle();frame.querySelector('[data-branch="'+k+'"]').focus();
      }};
    });
    return i?"B"+sub[i]+"　边数 "+part(i).length+"　接触点集 {"+p.map(name).join(", ")+"}":
      bits.map(k=>"B"+sub[k]+"　"+part(k).length+" 条边").join("　·　");
  }
  function steps(i){
    const shift=i===3?50:0, after=[[183+shift,141],[43+shift,141],[97+shift,36],[269+shift,36],[323+shift,141]];
    const drawing=i<2?d.original.map((e,j)=>line(pos,e,!i?"":j>=d.retained.length?"remove":j===0?"selected":"")).join("")+
      pos.map((v,j)=>dot(v,String(j),i&&(j===1||j===2))).join(""):
      d.star.map(e=>line(after,e,"")).join("")+
      after.map((v,j)=>dot(v,j?String(d.pick[j]):"1,2",j===0)).join("")+(i===2?dot(pos[4],"4",false):"");
    frame.innerHTML='<svg viewBox="0 0 468 178" role="img" aria-label="图 3.19　'+buttons[i].textContent+'">'+drawing+'</svg>';
    return ["G　7 个顶点　·　8 条边","删去三条虚线边。","收缩边 12，将顶点 1 和 2 合并为一个顶点。","删去孤立点 4，得到星 K₁,₄。"][i];
  }
  function show(i){
    buttons.forEach((b,j)=>b.setAttribute("aria-pressed",i===j));
    $("branchStat").textContent=minor?steps(i):branches(i);
  }
  buttons.forEach((b,i)=>b.onclick=()=>show(i));
  show(0);
}
const splitViews=new Set(["text-3.2-figure315","def-3.2-p140-2","thm-3.2.1","problem-3.2.1"]);
function splitPanel(){
  return '<figure id="splitPanel" class="viz"><div class="vizBar">'+
    '<label>选择一条边 <select id="splitWay"></select></label>'+
    '<label><input id="splitRemoved" type="checkbox" checked> 显示删去的两条边</label></div>'+
    '<div id="splitPlots"></div><div id="splitStat" aria-live="polite"></div>'+
    '<figcaption>图 3.15　选择 K₃,₃ 的一条边，在两幅图中查看对应的路。虚线表示从 Petersen 图中删去的边。</figcaption></figure>';
}
function initSplit(){
  const routes=db.subdivision, names=["x₁","y₃","z₄","z₃","y₂","y₁","z₂","x₃","x₂","z₁"];
  const view=db.views[2], key=(a,b)=>Math.min(a,b)*10+Math.max(a,b);
  const used=new Set(routes.flatMap(p=>p.slice(1).map((b,i)=>key(p[i],b))));
  const extra=view.edges.map(([a,b])=>[view.nodes[a],view.nodes[b]]).filter(([a,b])=>!used.has(key(a,b)));
  const outer=i=>{const theta=(-.5+i%5*.4)*Math.PI,r=i<5?156:74;
    return [180+r*Math.cos(theta),182+r*Math.sin(theta)];};
  const left=[[33,44],[327,302],[180,302],[266,173],[327,173],[327,44],[246,266],[33,302],[33,173],[114,266]];
  const right=names.map((_,i)=>outer(i));
  const label=p=>names[p[0]]+"−"+names[p.at(-1)], option=$("splitWay");
  option.innerHTML='<option value="-1">全部九条路</option>'+routes.map((p,i)=>'<option value="'+i+'">'+label(p)+'</option>').join('');
  const poly=(pts,p)=>"M"+p.map(i=>pts[i].join(",")).join("L");
  function draw(pts,title,withExtra){
    return '<div><svg viewBox="0 0 360 340" role="group" aria-label="'+title+'">'+
      (withExtra?extra.map(p=>'<path data-extra="" d="'+poly(pts,p)+'"/>').join(""):"")+
      routes.map((p,i)=>'<g data-route="'+i+'" role="button" tabindex="0" aria-pressed="false" aria-label="'+label(p)+'">'+
      '<path d="'+poly(pts,p)+'"/><path class="target" d="'+poly(pts,p)+'"/></g>').join("")+
      pts.map(([x,y],v)=>'<g class="splitNode" data-v="'+v+'" transform="translate('+x+' '+y+')"><circle r="17"/>'+
        '<text y="1">'+names[v]+'</text></g>').join("")+'</svg><b>'+title+'</b></div>';
  }
  const panel=$("splitPlots");
  panel.innerHTML=draw(left,"K₃,₃ 的细分图",false)+draw(right,"Petersen 图",true);
  const removed=$("splitRemoved");
  function show(){
    const i=+option.value, p=routes[i];
    panel.querySelectorAll("[data-route]").forEach(e=>{
      e.setAttribute("aria-pressed",+e.dataset.route===i?"true":"false");
      e.classList.toggle("faint",i!==-1&&+e.dataset.route!==i);
    });
    panel.querySelectorAll("[data-v]").forEach(e=>e.classList.toggle("mark",!!p?.includes(+e.dataset.v)));
    panel.querySelectorAll("[data-extra]").forEach(e=>e.style.display=removed.checked?"":"none");
    $("splitStat").textContent=p?label(p)+"　↔　"+p.map(v=>names[v]).join("−")+"　　路长 "+(p.length-1):
      "9 条路　·　13 条边　·　4 个内部顶点";
  }
  panel.querySelectorAll("[data-route]").forEach(e=>{
    e.onclick=()=>{option.value=option.value===e.dataset.route?"-1":e.dataset.route;show();};
    e.onkeydown=ev=>{if(ev.key==="Enter"||ev.key===" "){ev.preventDefault();e.onclick();}};
  });
  option.onchange=removed.onchange=show;
  show();
}
const fanViews=new Set(["def-4.3-p183-1","def-4.3-p183-2","def-4.3-p183-3","text-4.3-fan-tree",
  "text-4.3-figure413","thm-4.3.3","ex-4.3.4","text-4.3-figure414","text-4.3-segment","text-4.3-length","ex-4.3.5"]);
function fanPanel(){
  return '<figure class="viz" id="fanPanel"><div class="vizBar" id="fanViews">'+
    '<button data-fan="0">图 4.13</button><button data-fan="1">图 4.14</button></div>'+
    '<div id="fanPlot"></div><div id="fanChoices" class="vizBar"></div>'+
    '<div id="fanStats" role="status"></div><figcaption id="fanCaption"></figcaption></figure>';
}
function initFan(id){
  const {four,six,cycles}=db.flows.fans, panel=$("fanPlot"),actions=$("fanChoices");
  const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],tips=["y₁","y₂","y₃","y₄"],labels=["b","y","v","u","c","z"];
  const names=["by","yv","uv","uc","cz","zb"];
  let circle=["ex-4.3.4","text-4.3-figure414","text-4.3-segment","text-4.3-length","ex-4.3.5"].includes(id);
  let edge=2,chosen=[1,2];
  function update(){
    const ends=circle?(edge<0?[]:[edge,(edge+1)%6]):chosen;
    const selected=circle?edge:pairs.findIndex(p=>p.every(i=>chosen.includes(i)));
    for(const el of panel.querySelectorAll("[data-arm]")){
      const yes=ends.includes(+el.dataset.arm);
      el.classList.toggle("selected",yes);
      if(el.hasAttribute("role"))el.setAttribute("aria-pressed",String(yes));
    }
    for(const el of panel.querySelectorAll("[data-rim]")){
      const omitted=+el.dataset.rim===edge;
      el.classList.toggle("omitted",omitted);
      el.setAttribute("aria-pressed",String(omitted));
    }
    panel.classList.toggle("centerOn",ends.length>0);
    for(const b of actions.querySelectorAll("button"))b.setAttribute("aria-pressed",String(+b.dataset.choice===selected));
    const status=$("fanStats");
    if(circle){
      status.textContent=edge<0?"原圈　·　圈长 6":"用长为 "+(cycles[edge].length-6)+" 的路代替边 "+names[edge]+
        "，圈长由 6 增至 "+(cycles[edge].length-1)+"。";
    }else{
      const [i,j]=ends;
      status.textContent=tips[i]+"、"+tips[j]+"　·　路长 "+(four[i].length-1)+" + "+(four[j].length-1)+" = "+(four[i].length+four[j].length-2);
    }
  }
  function build(){
    $("fanViews").querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.fan===+circle)));
    const paths=circle?six:four;
    const pts=[circle?[200,200]:[34,157]];
    paths.forEach((p,i)=>{
      const a=Math.PI*(i/3-.5);
      const [x,y]=circle?[200+151*Math.cos(a),200+151*Math.sin(a)]:[464,49+72*i];
      p.slice(1).forEach((v,j)=>{
        const t=(j+1)/(p.length-1);
        pts[v]=[(1-t)*pts[0][0]+t*x,(1-t)*pts[0][1]+t*y];
      });
    });
    const at=v=>'translate('+pts[v].join(",")+')';
    const rim=circle?six.map((p,i)=>{
      const line="M"+pts[p.at(-1)].join(",")+"A151,151 0 0 1 "+pts[six[(i+1)%6].at(-1)].join(",");
      return '<g data-rim="'+i+'" role="button" tabindex="0" aria-label="'+names[i]+'"><path d="'+line+
        '"/><path class="hit" d="'+line+'"/></g>';
    }).join(""):'<ellipse cx="464" cy="157" rx="42" ry="143"/><text x="522" y="58">Y</text>';
    const arms=paths.map((p,i)=>{
      return '<g data-arm="'+i+'"><path d="M'+p.map(v=>pts[v].join(",")).join("L")+'"/>'+
        p.slice(1,-1).map(v=>'<circle transform="'+at(v)+'" r="8"/>').join("")+'</g>';
    }).join("");
    const nodes=paths.map((p,i)=>{
      const v=p.at(-1),label=(circle?labels:tips)[i];
      return '<g data-arm="'+i+'" transform="'+at(v)+'"'+(circle?'':' role="button" tabindex="0" aria-label="'+label+'"')+
        '><circle class="tip" r="'+(circle?17:22)+'"/><text y="1">'+label+'</text></g>';
    }).join("");
    panel.innerHTML='<svg role="group" aria-label="'+(circle?"图 4.14":"图 4.13")+'" viewBox="'+
      (circle?"0 0 400 400":"0 0 550 315")+'">'+rim+arms+nodes+'<g class="hub" transform="'+at(0)+
      '"><circle r="18"/><text y="1">x</text></g></svg>';
    panel.classList.toggle("round",circle);
    const nav=circle?["原圈",...names]:pairs.map(([i,j])=>tips[i]+tips[j]);
    actions.setAttribute("role","group");
    actions.setAttribute("aria-label",circle?"选择要替换的边":"选择两个端点");
    actions.innerHTML=nav.map((t,i)=>'<button data-choice="'+(circle?i-1:i)+'">'+t+'</button>').join("");
    for(const b of actions.querySelectorAll("button"))b.onclick=()=>{
      const c=+b.dataset.choice;
      if(circle)edge=c;else chosen=[...pairs[c]];
      update();
    };
    for(const g of panel.querySelectorAll('[role="button"]')){
      g.onclick=()=>{
        if(circle)edge=+g.dataset.rim;
        else{
          const a=+g.dataset.arm;
          chosen=[chosen[1]===a?chosen[0]:chosen[1],a];
        }
        update();
      };
      g.onkeydown=e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();g.onclick();}};
    }
    $("fanCaption").textContent=circle?"点选圈上的边，可查看替换结果。虚线表示被替换的边。":"点选两个端点，可查看经过 x 的路。";
    update();
  }
  $("fanViews").querySelectorAll("button").forEach(b=>b.onclick=()=>{circle=!!+b.dataset.fan;build();});
  build();
}
function cubePanel(){
  return '<figure class="viz" id="cubePanel"><div class="vizBar" id="cubeInputs">'+
    '<label>维数 <select id="cubeDim">'+db.flows.cube.map((_,i)=>'<option>'+(i+1)+'</option>').join("")+'</select></label>'+
    '<div id="cubeEnds"><div>起点 <span id="cubeX"></span></div><button id="cubeSwap">互换</button>'+
    '<div>终点 <span id="cubeY"></span></div></div></div>'+
    '<div role="status" id="cubeInfo"></div><div id="cubeRows"></div>'+
    '<figcaption>点击二进制串中的一位即可翻转。起点和终点不能相同。每条路上，新翻转的数字用颜色标出。各条路除起点、终点外没有公共顶点。</figcaption></figure>';
}
function initCube(){
  const dim=$("cubeDim"),ends=[$("cubeX"),$("cubeY")];
  let n=4,values=[0,11];
  dim.value=String(n);
  const bits=x=>x.toString(2).padStart(n,"0");
  const bit=i=>1<<(n-1-i);
  function draw(){
    ends.forEach((e,u)=>{
      [...e.children].forEach((b,i)=>{
        b.disabled=(values[u]^bit(i))===values[1-u];
        b.textContent=bits(values[u])[i];
        b.setAttribute("aria-label",(u?"终点":"起点")+"　第 "+(i+1)+" 位　"+b.textContent);
      });
    });
    const paths=db.flows.cube[n-1][values[0]][values[1]];
    const d=bits(values[0]^values[1]).replaceAll("0","").length;
    $("cubeInfo").textContent="距离 "+d+"　·　"+n+" 条内点不交路　·　"+d+" 条最短路";
    $("cubeRows").innerHTML=paths.map((path,i)=>{
      const words=path.map((w,k)=>{
        const last=bits(path[k-1]??w);
        const v=[...bits(w)].map((b,j)=>b===last[j]?b:'<b>'+b+'</b>').join("");
        return '<span class="cubeStep">'+(k?'<span aria-hidden="true">→</span>':'')+
          '<span class="cubeWord">'+v+'</span></span>';
      });
      return '<div class="cubeRow" data-size="'+(path.length-1)+'"><div class="cubeLabel">先翻转第 '+(i+1)+
        ' 位 <span>路长 '+(path.length-1)+'</span></div><div class="cubeRoute">'+words.join("")+'</div></div>';
    }).join("");
  }
  function build(){
    ends.forEach((e,u)=>{
      e.replaceChildren();
      for(let i=0;i<n;i++){
        const b=document.createElement("button");
        b.onclick=()=>{values[u]^=bit(i);draw();};
        e.append(b);
      }
    });
    draw();
  }
  $("cubeSwap").onclick=()=>{values.reverse();draw();};
  dim.onchange=()=>{n=+dim.value;values=[0,(1<<n)-1];build();};
  build();
}
const parameterViews=new Set(["text-4.3-figure412","text-4.3-realize","text-4.3-criteria","thm-4.3.1",
  "cor-4.3.1.1","problem-4.3.3","problem-4.3.4","problem-4.3.5","problem-4.3.6"]);
function parameterPanel(){
  return '<figure class="viz" id="parameterPanel"><div class="vizBar" id="parameterTabs">'+
    '<button data-family="0">图 4.12</button><button data-family="1">按参数构造</button></div>'+
    '<div id="parameterInputs" class="vizBar">'+["阶 ν","最小度 δ","点连通度 κ","边连通度 λ"].map((s,i)=>
      '<label>'+s+'<select id="param'+i+'"></select></label>').join("")+'</div>'+
    '<div id="cliqueGraph"></div><div class="vizBar" id="witnessTabs">'+
    ["最小分离集","最小边割","最小度顶点"].map((s,i)=>'<button data-witness="'+i+'">'+s+' <b></b></button>').join("")+
    '</div><div id="witnessNav" class="vizBar"><button id="witnessPrev">上一个</button>'+
    '<span id="witnessCount"></span><button id="witnessNext">下一个</button></div>'+
    '<div id="witnessFact" aria-live="polite"></div><figcaption id="witnessNote"></figcaption></figure>';
}
function initParameters(id){
  const dbRows=db.flows.parameters,book={values:[10,4,2,3],links:db.flows.figure412};
  const inputs=[0,1,2,3].map(i=>$("param"+i));
  const examples={"problem-4.3.3":[8,4,2,4],"problem-4.3.4":[7,4,3,4],"problem-4.3.5":[9,3,1,1]};
  let wanted=examples[id]||book.values.slice(),custom=id.startsWith("problem-")||id==="text-4.3-criteria"||id==="text-4.3-realize";
  let tab=id==="problem-4.3.5"?1:0,position=0,n,d,k,l,edges,vertices,items,degree;
  const bit=(m,i)=>m>>i&1,showSet=L=>"{"+L.join(", ")+"}";
  function inspect(){
    const all=(1<<n)-1,adj=vertices.map(()=>0);
    edges.forEach(([a,b])=>{adj[a]|=1<<b;adj[b]|=1<<a;});
    degree=adj.map(m=>vertices.filter(i=>bit(m,i)).length);
    const small=vertices.filter(i=>degree[i]===d),cuts=[],seps=[];
    for(let m=0;m<all;m++){
      if(k<n-1&&vertices.reduce((s,i)=>s+bit(m,i),0)===k){
        const rest=all^m;
        let seen=0,next=rest&-rest;
        while(next){
          const v=next&-next;
          seen|=v;
          next=(next|adj[31-Math.clz32(v)])&rest&~seen;
        }
        if(seen!==rest)seps.push(m);
      }
      if((m&1)&&edges.reduce((s,[x,y])=>s+(bit(m,x)^bit(m,y)),0)===l)cuts.push(m);
    }
    items=[seps,cuts,small];
  }
  function show(){
    const list=items[tab],active=list[position],del=tab===0&&list.length?active:0;
    const cross=([x,y])=>tab===1&&bit(active,x)!==bit(active,y);
    $("witnessNav").hidden=list.length<2;
    $("witnessCount").textContent="第 "+(position+1)+" 个，共 "+list.length+" 个";
    $("witnessTabs").querySelectorAll("button").forEach((b,i)=>{
      b.setAttribute("aria-pressed",String(i===tab));
      b.querySelector("b").textContent=["κ="+k,"λ="+l,"δ="+d][i];
    });
    const split=d+1<n,span=split?682:326;
    const point=i=>{
      const side=i<=d, count=side?d+1:n-d-1, j=side?i:i-d-1;
      const t=(2*j-1)*Math.PI/count,r=count===1?0:count===2?81:121;
      return [(side?163:519)+(side?1:-1)*r*Math.cos(t),160+r*Math.sin(t)];
    };
    function edge(e){
      const [u,v]=e,[a,b]=point(u),[c,f]=point(v);
      const style=bit(del,u)||bit(del,v)?"removed":cross(e)?"divided":tab===2&&e.includes(active)?"incident":"";
      return '<path class="'+style+'" d="M'+a+' '+b+'L'+c+' '+f+'"><title>'+u+'–'+v+'</title></path>';
    }
    function node(i){
      const [a,b]=point(i),style=bit(del,i)?"removed":(tab===1&&bit(active,i))||(tab===2&&active===i)?"lit":"";
      return '<g class="'+style+'" transform="translate('+a+' '+b+')"><title>'+i+'　d('+i+')='+degree[i]+
        '</title><circle r="21"/><text>'+i+'</text></g>';
    }
    const svg='<svg viewBox="0 0 '+span+' 320" role="img" aria-label="ν='+n+'，δ='+d+'，κ='+k+'，λ='+l+'">'+
      edges.map(edge).join("")+vertices.map(node).join("")+'</svg>';
    $("cliqueGraph").classList.toggle("one",!split);
    $("cliqueGraph").innerHTML=svg;
    let fact="";
    if(tab===0){
      fact=k===n-1?"完全图没有分离集，按定义取 κ=ν−1。":k===0?"图已不连通，无需删点。":
        "删去顶点　"+showSet(vertices.filter(i=>bit(del,i)));
    }else if(tab===1){
      fact=n===1?"平凡图的顶点集没有非空真子集，按定义取 λ=0。":
        "两侧顶点　"+showSet(vertices.filter(i=>bit(active,i)))+"　"+showSet(vertices.filter(i=>!bit(active,i)))+
        "<br>边割中的边　"+(l?edges.filter(cross).map(([x,y])=>x+"–"+y).join("、"):"∅");
    }else fact="度为 "+d+" 的顶点　"+showSet(items[2])+"<br>d("+active+") = "+degree[active];
    $("witnessFact").innerHTML=fact;
    $("witnessNote").textContent=(tab===0&&del||tab===1&&l?"虚线表示删去的边。":"")+
      (custom?"仅列出能与前面各项同时实现的参数。":"");
  }
  function choose(){
    let remaining=dbRows;
    inputs.forEach((sel,i)=>{
      const values=[...new Set(remaining.map(r=>r.values[i]))];
      if(!values.includes(wanted[i]))wanted[i]=values[0];
      sel.innerHTML=values.map(x=>"<option>"+x+"</option>").join("");
      sel.value=String(wanted[i]);
      remaining=remaining.filter(r=>r.values[i]===wanted[i]);
    });
    const graph=custom?remaining[0]:book;
    [n,d,k,l]=graph.values;
    vertices=Array.from({length:n},(_,i)=>i);
    edges=graph.links.slice();
    for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)if((x<=d)===(y<=d))edges.push([x,y]);
    $("parameterInputs").hidden=!custom;
    $("parameterTabs").querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.family===+custom)));
    inspect();position=0;show();
  }
  inputs.forEach((s,i)=>s.onchange=()=>{wanted[i]=+s.value;choose();});
  $("parameterTabs").querySelectorAll("button").forEach(b=>b.onclick=()=>{custom=!!+b.dataset.family;choose();});
  $("witnessTabs").querySelectorAll("button").forEach(b=>b.onclick=()=>{tab=+b.dataset.witness;position=0;show();});
  const move=t=>{const a=items[tab].length;if(a){position=(position+a+t)%a;show();}};
  $("witnessPrev").onclick=()=>move(-1);
  $("witnessNext").onclick=()=>move(1);
  choose();
}

const shortcutViews=new Set(["lem-p175","text-4.2-remove","text-4.2-flip"]);
function shortcutPanel(){
  return '<figure id="shortcutPanel" class="viz"><div class="vizBar" id="removalTabs"></div>'+
    '<div id="removalGraph"></div><div id="removalFact" aria-live="polite"></div><figcaption id="removalNote"></figcaption></figure>';
}
function initShortcut(){
  const {ends,paths}=db.flows.shortcut,bar=$("removalTabs");
  const points=[[35,140],[168,47],[474,233],[168,233],[321,233],[321,47],[474,47],[607,140]];
  const verts=p=>[0,...p.map(i=>ends[i][1])].join(" → ");
  const labels=["原图","删最短路","删上方的路","删下方的路"];
  bar.innerHTML=labels.map((s,i)=>'<button data-remove="'+i+'">'+s+'</button>').join("");
  function show(j){
    const removed=paths[j-1]||[],keep=paths.slice(1).filter(p=>!p.some(e=>removed.includes(e)));
    const reached=new Set([0]);
    for(const v of reached)ends.forEach(([a,b],i)=>{if(a===v&&!removed.includes(i))reached.add(b);});
    const active=keep.flat();
    bar.querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.remove===j)));
    const arc=([a,b],i)=>{
      const [x,y]=points[a],[u,v]=points[b],mx=(x+u)/2,my=(y+v)/2;
      const k=removed.includes(i)?"gone":active.includes(i)?"kept":"";
      return '<g class="'+k+'" data-rarc="'+i+'"><title>'+a+' → '+b+'</title><path d="M'+x+' '+y+' L'+u+' '+v+'"/>'+
        '<polygon points="-8,-6 8,0 -8,6" transform="translate('+mx+' '+my+') rotate('+(Math.atan2(v-y,u-x)*180/Math.PI)+')"/></g>';
    };
    const node=([x,y],i)=>'<g class="'+(reached.has(i)?"lit":"off")+'" transform="translate('+x+' '+y+')"><circle r="23"/><text>'+i+'</text></g>';
    $("removalGraph").innerHTML='<svg viewBox="0 0 642 280" role="img" aria-label="'+labels[j]+'">'+ends.map(arc).join("")+points.map(node).join("")+'</svg>';
    $("removalFact").innerHTML='<div><b>λ(0, 7) = '+keep.length+'</b>　从 0 可达的顶点　{'+[...reached].sort().join(", ")+'}</div>'+
      (j?'<div class="deleted">删去的弧　'+removed.map(e=>ends[e].join("→")).join("、")+'</div>':"")+
      (keep.length?keep.map(p=>'<div>保留的路　'+verts(p)+'</div>').join(""):"<div>从 0 已无法到达 7。</div>");
    $("removalNote").textContent=j?"虚线表示删去的弧。":"原图中两条加粗的路没有公共弧。";
  }
  bar.querySelectorAll("button").forEach(b=>b.onclick=()=>show(+b.dataset.remove));
  show(0);
}

const separatorViews=new Set(["def-4.2-p166-1","def-4.2-p171-1","def-4.2-p171-2","def-4.2-p171-3","def-4.2-p171-4",
  "text-4.2-figure45","text-4.2-figure46","text-4.2-figure47","text-4.2-select","eq-4.2.4","eq-4.2.5","thm-4.2.2","cor-4.2.2","problem-4.2.1"]);
function separatorPanel(){
  return '<figure class="viz" id="separatorPanel"><div id="splitTabs" class="vizBar"></div>'+
    '<div id="splitMode" class="vizBar"><button data-stage="0">原图</button><button data-stage="1">分裂图</button></div>'+
    '<div id="splitPlot"></div><div id="splitChoice" class="vizBar"><select id="splitS" aria-label="选择分离集"></select>'+
    '<button id="splitMin">最小分离集</button><button id="splitClear">清空</button></div>'+
    '<div id="splitFact" aria-live="polite"></div><figcaption id="splitHint"></figcaption></figure>';
}
function initSeparator(id){
  const d=db.flows.split, titles=["图 4.5(a) 有向图","图 4.5(b) 无向图","图 4.6","图 4.7"];
  let view=id==="cor-4.2.2"||id==="problem-4.2.1"?1:
    id==="text-4.2-figure46"||id==="def-4.2-p171-4"?2:
    ["eq-4.2.5","text-4.2-figure47","text-4.2-select","thm-4.2.2"].includes(id)?3:0;
  let stage=true, gone=[];
  const plot=$("splitPlot"),tabs=$("splitTabs"),box=$("splitS");
  tabs.innerHTML=titles.map((s,j)=>'<button data-split="'+j+'">'+s+'</button>').join("");
  const tag=s=>s.join(",");
  function show(focus){
    const single=view===2, und=view===1, small=view<2, split=!small&&stage;
    const n=small?8:6, changed=single?[0]:small?[]:[1,2,3,4];
    const base=small?db.flows.unit.ends:single?d.vertex:d.between;
    const edges=split?(single?d.one:d.all):base;
    const paths=single?[]:small?(und?d.three:d.two):d.paths;
    const cases=single?[]:small?(und?d.undirected:d.directed):d.cuts;
    const mins=cases.filter(s=>s.length===paths.length);
    const match=cases.findIndex(s=>tag(s)===tag(gone));
    const cur=mins.findIndex(s=>tag(s)===tag(gone));
    const names=small?["x","a","b","c","d","e","f","y"]:single?["u","w","r","s","a","b"]:["x","u","w","v","z","y"];
    const title=i=>names[i%n]+(split&&changed.includes(i%n)?(i>=n?"″":"′"):"");
    const side=s=>s.length?"{"+s.map(v=>names[v]).join(", ")+"}":"∅";
    tabs.querySelectorAll('button').forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.split===view)));
    $("splitMode").hidden=small;
    $("splitChoice").hidden=single;
    $("splitMode").querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.stage===Number(stage))));
    box.innerHTML='<option value="-1">选择分离集</option>'+cases.map((s,i)=>'<option value="'+i+'">'+(i+1)+" / "+cases.length+"　"+side(s)+'</option>').join("");
    box.value=String(match);
    $("splitMin").textContent="最小分离集"+(cur>=0?" "+(cur+1)+"/"+mins.length:"");
    const points=small?[[36,168],[182,43],[182,168],[182,293],[460,43],[460,168],[460,293],[606,168]]:
      single?[[73,split?270:168],[309,42],[309,168],[309,294],[563,42],[563,294],[73,66]]:
      split?[[34,168],[144,54],[144,282],[384,54],[384,282],[608,168],null,[257,54],[257,282],[497,54],[497,282]]:
        [[51,168],[196,54],[196,282],[446,54],[446,282],[591,168]];
    const vs=[...names.keys(),...(split?changed.map(i=>i+n):[])];
    const current=new Set([0]), trail=new Map();
    const inactive=(a,b,i)=>single?false:split?i>=base.length&&gone.includes(a):gone.includes(a)||gone.includes(b);
    const queue=[0];
    for(let k=0;k<queue.length;k++){
      const reach=(v,i)=>{if(!current.has(v)){current.add(v);queue.push(v);trail.set(v,[queue[k],i]);}};
      edges.forEach(([a,b],i)=>{
        if(inactive(a,b,i))return;
        if(a===queue[k])reach(b,i);
        if(und&&b===queue[k])reach(a,i);
      });
    }
    const through=[n-1], used=new Set();
    if(current.has(n-1))while(through[0]!==0){
      const [v,i]=trail.get(through[0]);through.unshift(v);used.add(i);
    }
    const routeIds=new Set(paths.flat());
    const makeLine=([a,b],i)=>{
      const [x,y]=points[a],[u,v]=points[b],dx=u-x,dy=v-y,len=Math.hypot(dx,dy);
      const inner=i>=base.length, reverse=edges.some(([aa,bb])=>aa===b&&bb===a);
      const curve=reverse?52:single&&split&&a===6&&b===1?-12:0;
      const cx=(x+u)/2-curve*dy/len,cy=(y+v)/2+curve*dx/len;
      const at=t=>[(1-t)**2*x+2*t*(1-t)*cx+t*t*u,(1-t)**2*y+2*t*(1-t)*cy+t*t*v];
      const z=inner? .54:.64,[mx,my]=at(z),[nx,ny]=at(z+.01);
      const strong=single?inner||a===0||b===0||a===6:gone.length?used.has(i):inner||routeIds.has(i);
      const cl=inactive(a,b,i)?"faded":strong?"active":"";
      return '<g data-sedge="'+i+'" class="'+cl+(inner?' internal':'')+'"><title>'+title(a)+(und?" − ":" → ")+title(b)+'</title>'+
        '<path d="M'+x+' '+y+' Q'+cx+' '+cy+' '+u+' '+v+'"/>'+
        (und?'':'<polygon points="-8,-5 7,0 -8,5" transform="translate('+mx+' '+my+') rotate('+Math.atan2(ny-my,nx-mx)*180/Math.PI+')"/>')+'</g>';
    };
    const makeNode=i=>{
      const [x,y]=points[i],v=i%n,click=!single&&v!==0&&v!==n-1,cut=gone.includes(v);
      const cl=cut?"cut":single?(v===0?"lit":""):current.has(i)?"lit":"";
      return '<g class="sv '+cl+'" transform="translate('+x+' '+y+')"'+(click?
        ' role="button" tabindex="0" data-sv="'+i+'" aria-label="'+title(i)+' ∈ S" aria-pressed="'+cut+'"':'')+
        '><circle r="22"/><text>'+title(i)+'</text></g>';
    };
    plot.innerHTML='<svg viewBox="0 0 642 336" role="group" aria-label="'+titles[view]+'">'+
      edges.map(makeLine).join("")+vs.map(makeNode).join("")+'</svg>';
    function toggle(i,key){
      const v=i%n;
      gone=gone.includes(v)?gone.filter(t=>t!==v):gone.concat(v).sort((a,b)=>a-b);
      show(key?i:null);
    }
    plot.querySelectorAll("[data-sv]").forEach(b=>{
      b.onclick=()=>toggle(+b.dataset.sv,false);
      b.onkeydown=e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();toggle(+b.dataset.sv,true);}};
    });
    if(focus!=null)plot.querySelector('[data-sv="'+focus+'"]').focus({preventScroll:true});
    $("splitMin").onclick=()=>{gone=mins[(cur+1)%mins.length];show();};
    box.onchange=()=>{gone=cases[+box.value]||[];show();};
    $("splitFact").innerHTML=single?'<b>|V| = '+vs.length+'　 |E| = '+edges.length+'</b>':
      '<div>删去的顶点　'+side(gone)+'　<b>'+(cur>=0?"最小分离集":match>=0?"已分离":"仍可达")+'</b></div>'+
      (gone.length&&current.has(n-1)?'<div>'+through.map(title).join(und?" − ":" → ")+'</div>':'')+
      '<div>κ(x,y) = ζ(x,y) = '+paths.length+'　分离集 '+cases.length+'　最小分离集 '+mins.length+'</div>';
    $("splitHint").textContent=single?"原来进入 u 的弧改为进入 u′，从 u 出发的弧改为从 u″ 出发。"+(split?"虚线表示新添的弧。":""):
      "点选中间顶点，可删去或恢复该点。"+(split?"分裂图中，删去一个中间顶点对应于删去连接其入口和出口的弧。":"")+
      (gone.length?"":split?"粗线标出两条边不交路。":"粗线标出"+(und?"三":"两")+"条内点不交路。");
  }
  function reset(){gone=view===0?[1,2]:view===1?[1,2,3]:[];show();}
  tabs.querySelectorAll("button").forEach(b=>b.onclick=()=>{view=+b.dataset.split;stage=true;reset();});
  $("splitMode").querySelectorAll("button").forEach(b=>b.onclick=()=>{stage=!!+b.dataset.stage;show();});
  $("splitClear").onclick=()=>{gone=[];show();};
  reset();
}

const packingViews=new Set(["thm-4.2.1","eq-4.2.1","eq-4.2.2","eq-4.2.3","text-4.2-figure43","text-4.2-support","def-4.2-p167-1","def-4.2-p167-2"]);
const labelViews=new Set(["ex-4.4.1","ex-4.4.2","text-4.4-early","text-4.4-queue","text-4.4-stamp",
  "text-4.4-table","text-4.4-backtrack","text-4.4-capacity","text-4.4-increase","def-4.4-p187-1",
  "thm-4.4.1","thm-4.4.2","eq-4.4.1","problem-4.4.1","problem-4.4.2","problem-4.4.3"]);
const boardViews={"ex-5.1.1":0,"text-5.1-figure58":0,"problem-5.1.3":1};
function dominoPanel(){
  return '<figure class="viz" id="dominoPanel"><div class="vizBar">'+
    '<select id="dominoBoard" aria-label="棋盘"><option value="0">图 5.8</option>'+
    '<option value="1">8×8 · 去掉左上角与右下角</option>'+
    '<option value="2">8×8 · 去掉右上角与左下角</option></select>'+
    '<button id="dominoGrid">方格</button><button id="dominoNet">邻接图</button></div>'+
    '<div id="dominoPlot"></div><div class="vizBar" id="dominoCount" aria-live="polite"></div>'+
    '<div class="vizBar"><button id="dominoSolve">查看最多能放多少块</button>'+
    '<button id="dominoClear">清空</button></div><figcaption id="dominoNote"></figcaption></figure>';
}
function initDomino(id){
  const board=$("dominoBoard"),plot=$("dominoPlot"),data=db.matching.boards;
  let net=id==="text-5.1-figure58",pairs=[],pick=null;
  board.value=String(boardViews[id]);
  function near(a,b,n){
    return Math.abs(a%n-b%n)+Math.abs(Math.floor(a/n)-Math.floor(b/n))===1;
  }
  function draw(focus){
    const {n,cells,tiles}=data[+board.value],s=50,
      cx=v=>s*(v%n+.5),cy=v=>s*(Math.floor(v/n)+.5),dark=v=>(v%n+Math.floor(v/n))%2===0,
      used=new Set(pairs.flat()),l=cells.filter(dark).length-pairs.length,
      r=cells.length-pairs.length*2-l,done=pairs.length===tiles.length;
    const blocks=cells.map(v=>'<rect class="sq '+(dark(v)?"deep":"pale")+'" x="'+(cx(v)-24)+
      '" y="'+(cy(v)-24)+'" width="48" height="48" rx="3"/>').join("");
    const path=(a,b,sel)=>'<path class="'+(sel?"linked":"wire")+'" d="M'+cx(a)+' '+cy(a)+
      ' L'+cx(b)+' '+cy(b)+'"/>';
    let body=net?cells.map(v=>[v+1,v+n].filter(u=>cells.includes(u)&&near(u,v,n))
      .map(u=>path(v,u,false)).join("")).join(""):blocks;
    body+=pairs.map(([a,b])=>net?path(a,b,true):'<rect class="bone" x="'+(Math.min(cx(a),cx(b))-21)+
      '" y="'+(Math.min(cy(a),cy(b))-21)+'" width="'+(42+Math.abs(cx(a)-cx(b)))+
      '" height="'+(42+Math.abs(cy(a)-cy(b)))+'" rx="9"/>'+path(a,b,true)).join("");
    body+=cells.map((v,i)=>{
      const marked=used.has(v)||v===pick,can=pick!==null&&!used.has(v)&&near(pick,v,n);
      const cls=(dark(v)?"deep":"pale")+(used.has(v)?" placed":"")+
        (v===pick?" pending":can?" possible":done&&!used.has(v)?" last":"");
      const label=n===4?String(i+1):String(Math.floor(v/n)+1)+" 行 "+(v%n+1)+" 列";
      return '<g class="'+cls+'" data-cell="'+v+'" transform="translate('+cx(v)+' '+cy(v)+
        ')" tabindex="'+(v===(focus??cells[0])?0:-1)+'" role="button" aria-label="'+label+" "+
        (dark(v)?"深色":"浅色")+'" aria-pressed="'+String(marked)+'">'+
        '<rect class="touch" x="-24" y="-24" width="48" height="48" rx="4"/>'+
        (net||used.has(v)?'<circle r="'+(net?15:11)+'"/>':"")+
        (n===4?'<text>'+(i+1)+'</text>':"")+'</g>';
    }).join("");
    plot.innerHTML='<svg viewBox="-2 -2 '+(n*s+4)+' '+(n*s+4)+'" aria-label="'+board.selectedOptions[0].text+
      '">'+body+'</svg>';
    $("dominoGrid").setAttribute("aria-pressed",String(!net));
    $("dominoNet").setAttribute("aria-pressed",String(net));
    $("dominoClear").disabled=!pairs.length&&pick===null;
    $("dominoCount").innerHTML='<b>已放 '+pairs.length+' 块</b>还剩 '+(l+r)+' 格'+
      '<span class="deep">深色 '+l+'</span><span class="pale">浅色 '+r+'</span>';
    $("dominoNote").textContent=done?
      "每块骨牌恰好覆盖一深一浅两个方格。剩下的两个方格颜色相同，已达到上界。":
      "依次选择两个有公共边的方格，放置一块骨牌。点选已放置的骨牌可将其取走。";
    if(focus!=null)plot.querySelector('[data-cell="'+focus+'"]').focus({preventScroll:true});
  }
  function choose(v){
    const i=pairs.findIndex(p=>p.includes(v));
    if(i>=0){pairs.splice(i,1);pick=null;}
    else if(pick!==null&&near(pick,v,data[+board.value].n)){pairs.push([pick,v]);pick=null;}
    else pick=v===pick?null:v;
    draw(v);
  }
  plot.onclick=e=>{const t=e.target.closest("[data-cell]");if(t)choose(+t.dataset.cell);};
  plot.onkeydown=e=>{
    const t=e.target.closest("[data-cell]");if(!t)return;
    const v=+t.dataset.cell,{n,cells}=data[+board.value];
    if(e.key==="Enter"||e.key===" "){e.preventDefault();choose(v);return;}
    if(e.key==="Escape"){pick=null;draw(v);return;}
    const d={ArrowLeft:-1,ArrowRight:1,ArrowUp:-n,ArrowDown:n}[e.key];
    if(d){e.preventDefault();if(cells.includes(v+d)&&near(v,v+d,n))draw(v+d);}
  };
  board.onchange=$("dominoClear").onclick=()=>{pairs=[];pick=null;draw();};
  $("dominoSolve").onclick=()=>{pairs=data[+board.value].tiles.slice();pick=null;draw();};
  $("dominoGrid").onclick=()=>{net=false;draw();};
  $("dominoNet").onclick=()=>{net=true;draw();};
  draw();
}
const scheduleIds=new Set(["def-5.4-p241-1","ex-5.4.4","text-5.4-figure518","text-5.4-shorter","text-5.4-sequence",
  "text-5.4-figure519a","text-5.4-recover","text-5.4-figure519b","text-5.4-paths","text-5.4-six","problem-5.4.6"]);
const marriageIds=new Set(["def-5.4-p244-1","text-5.4-figure520","text-5.4-stable","algorithm-5.4-deferred","text-5.4-ties"]);
function pairingPanel(stable){
  const opts=stable?["全部婚配","8 种弱稳定方案","10 种最高分方案","Gale–Shapley 算法"]:["例 5.4.4","习题 5.4.6","三个零件的反例","图 5.19"];
  return '<figure class="viz" id="assignPanel"><div class="vizBar"><select aria-label="'+(stable?"婚配":"加工顺序")+'" id="pairSelect">'+
    opts.map((t,i)=>'<option value="'+i+'">'+t+'</option>').join("")+
    '</select><span class="vizBar" id="pairMode"></span></div><div id="assignTabs" class="vizBar"></div>'+
    '<div id="assignWork"><div id="assignBoard"></div><div id="assignGraph"></div></div>'+
    '<div id="jobRoute"></div><div id="assignTools" class="vizBar"></div><div id="assignInfo" aria-live="polite"></div>'+
    '<figcaption id="assignCaption"></figcaption></figure>';
}
function pairButton(k,i,t,sel){
  return '<button data-'+k+'="'+i+'"'+(sel===undefined?'':' aria-pressed="'+sel+'"')+'>'+t+'</button>';
}
function pairStep(cur,n,first=false){
  return (first?pairButton("step",0,"从头开始"):"")+pairButton("step",(cur+n-1)%n,first?"上一步":"前一个")+
    '<span>'+(cur+1)+' / '+n+'</span>'+pairButton("step",(cur+1)%n,first?"下一步":"后一个");
}
function pairClick(handler){
  $("assignPanel").onclick=e=>{
    const b=e.target.closest("button");if(!b)return;
    const [k,v]=Object.entries(b.dataset)[0],restore=b===document.activeElement;
    handler(k,+v);
    if(restore&&k!=="step")$("assignPanel").querySelector('[data-'+k+'="'+v+'"]')?.focus({preventScroll:true});
  };
}
function drawPairing({board,title,labels,M,edges=[],alert=[],here=[],X,Y,letters}){
  const idx=board.map((_,i)=>i);
  const has=(a,i,j)=>a.some(e=>e[0]===i&&e[1]===j);
  const line=([i,j],cls)=>'<line class="'+cls+'" x1="'+(25+i*306/(idx.length-1))+'" x2="'+
    (25+j*306/(idx.length-1))+'" y1="25" y2="183"/>';
  const vertex=(i,k,f)=>'<g class="'+(here.some(e=>e[k]===i)?"here":"")+'" transform="translate('+
    (25+i*306/(idx.length-1))+' '+(25+k*158)+')"><circle r="19"/><text>'+f(i)+'</text></g>';
  $("assignBoard").innerHTML='<table aria-label="'+title+'"><thead><tr><th>'+letters+'</th>'+
    idx.map(j=>'<th scope="col">'+Y(j)+'</th>').join("")+(labels?'<th scope="col">ℓ</th>':"")+
    '</tr></thead><tbody>'+idx.map(i=>'<tr><th scope="row">'+X(i)+'</th>'+idx.map(j=>
      '<td class="'+[has(M,i,j)?"chosen":"",has(edges,i,j)?"tight":"",has(alert,i,j)?"issue":""].join(" ")+'">'+
      board[i][j]+'</td>').join("")+(labels?'<td class="dual">'+labels[0][i]+'</td>':"")+'</tr>').join("")+
    (labels?'<tr><th scope="row">ℓ</th>'+labels[1].map(z=>'<td class="dual">'+z+'</td>').join("")+'<td></td></tr>':"")+
    '</tbody></table>';
  $("assignGraph").innerHTML='<svg viewBox="0 0 356 208" role="img" aria-label="'+title+'">'+
    edges.map(e=>line(e,"edge")).join("")+M.map(e=>line(e,"in")).join("")+alert.map(e=>line(e,"exception")).join("")+
    idx.map(i=>vertex(i,0,X)+vertex(i,1,Y)).join("")+'</svg>';
}
function initJobs(id){
  const d=db.matching.jobs,sel=$("pairSelect"),tools=$("assignTools"),info=$("assignInfo"),caption=$("assignCaption");
  const J=i=>"J"+"₁₂₃₄₅₆"[i],X=i=>J(i)+"′",Y=i=>J(i)+"″",b=pairButton;
  let f={"problem-5.4.6":1,"text-5.4-shorter":2,"text-5.4-figure519a":3,"text-5.4-recover":3,
    "text-5.4-figure519b":3,"text-5.4-paths":3,"text-5.4-six":3}[id]||0;
  let option={"text-5.4-figure519b":1,"text-5.4-paths":2,"text-5.4-six":3}[id]||0;
  let label=+(id!=="text-5.4-figure519b"),mode=+(id==="text-5.4-figure518"),cur=0,pick=-1;
  sel.value=f;
  const eq=(a,p)=>a.join()===p.join();
  function list(){
    return d.tables[f].routes.filter(z=>!mode||z[2]).sort((a,b)=>a[1]-b[1]||a[0].join().localeCompare(b[0].join()));
  }
  function go(p){
    mode=0;
    cur=list().findIndex(z=>eq(z[0],p));
  }
  function draw(){
    const fig=f===3,c=d.tables[fig?0:f],t=c.board,rows=[],paths=fig?[]:list(),item=fig?null:paths[cur];
    const p=fig?d.book[option===1?2:3]:item[0],cyc=fig&&!option,full=fig&&option===3;
    const M=cyc?d.cycle:full?d.actual:p.slice(1).map((j,i)=>[p[i],j]);
    const l=fig&&!cyc?d.labels[label]:null;
    const edges=l?d.switched.flatMap((row,i)=>row.flatMap((v,j)=>l[0][i]+l[1][j]===v?[[i,j]]:[])):
      t.flatMap((row,i)=>row.flatMap((v,j)=>i!==j&&v<=t[j][i]?[[i,j]]:[]));
    const alert=cyc?d.cycle.filter(([i,j])=>d.cycle.some(([x,y])=>x===j&&y===i)):
      M.filter(a=>!edges.some(e=>eq(a,e)));
    $("pairMode").innerHTML=fig?(cyc?"":["印刷标号","修正标号"].map((s,i)=>b("label",i,s,label===i)).join("")):
      ["全部顺序","只沿图 D 的弧"].map((s,i)=>b("mode",i,s,mode===i)).join("");
    $("assignTabs").innerHTML=fig?["匹配 M′","末件为 6","末件为 5","六阶完备匹配"].map((a,i)=>b("option",i,a,i===option)).join(""):
      (f===0?d.book.slice(0,2).map((a,i)=>b("example",i,"教材顺序 "+(i+1),eq(p,a))).join(""):"")+
      c.best.map((a,i)=>b("best",i,"最优顺序"+(c.best.length>1?" "+(i+1):""),eq(p,a))).join("");
    drawPairing({board:l?d.switched:t,title:l?"变换后的矩阵":"调整时间",labels:l,M,edges,alert,here:alert,X,Y,letters:l?"W′":"T"});
    $("jobRoute").innerHTML=cyc||full?"":p.map((x,i)=>(i?'<span class="jobCost">'+t[p[i-1]][x]+'</span>':"")+
      (fig?'<span class="jobPart">'+J(x)+'</span>':b("job",i,J(x),i===pick))).join("");
    tools.innerHTML=fig?"":pairStep(cur,paths.length);
    if(cyc){
      rows.push("有向圈　"+J(1)+" → "+J(4)+" → "+J(1),"匹配的权　"+M.reduce((s,[i,j])=>s+t[i][j],0));
      caption.textContent="虚线标出有向圈对应的两条匹配边。";
    }else if(fig){
      rows.push("W′ 下的权　"+M.reduce((s,[i,j])=>s+d.switched[i][j],0)+"　 W 下的权　"+M.reduce((s,[i,j])=>s+t[i][j],0));
      const diff=d.drawn.filter(e=>!edges.some(a=>eq(a,e)));
      rows.push("等子图　"+edges.length+" 条边"+(diff.length?"　"+X(1)+Y(2)+" 不在等子图中":""));
      caption.textContent=(full?"删去 "+X(4)+Y(1)+" 后得到末件为 5 的顺序。":"")+
        "边框标出等子图中的边，底色标出匹配。虚线表示不在等子图中的匹配边。";
    }else{
      rows.push("用时　"+M.map(([i,j])=>t[i][j]).join(" + ")+" = "+item[1]+" 分钟","最短时间　"+paths[0][1]+" 分钟");
      if(alert.length)rows.push("图 D 中没有弧 "+alert.map(([i,j])=>J(i)+"→"+J(j)).join("、"));
      caption.textContent="依次选中两个零件，即可交换它们的位置。边框标出图 D 的弧，底色标出加工顺序中相继加工的两件。";
    }
    info.innerHTML=rows.map(s=>"<div>"+s+"</div>").join("");
  }
  if(id==="ex-5.4.4")go(d.book[2]);
  sel.onchange=()=>{f=+sel.value;pick=-1;cur=mode=option=0;draw();};
  pairClick((k,v)=>{
    if(k==="job"){
      if(pick===-1)pick=v;
      else{
        const a=list()[cur][0].slice();
        [a[pick],a[v]]=[a[v],a[pick]];
        go(a);pick=-1;
      }
    }else{
      pick=-1;
      if(k==="step")cur=v;
      if(k==="mode"){mode=v;cur=0;}
      if(k==="option")option=v;
      if(k==="label")label=v;
      if(k==="example")go(d.book[v]);
      if(k==="best")go(d.tables[f].best[v]);
    }
    draw();
  });
  draw();
}
function initStable(id){
  const {stable:d,assignment:a}=db.matching,sel=$("pairSelect"),tools=$("assignTools"),info=$("assignInfo");
  const b=pairButton,X=i=>"x"+"₁₂₃₄₅"[i],Y=i=>"y"+"₁₂₃₄₅"[i],w=a.cases[0].board;
  let f=["text-5.4-stable","algorithm-5.4-deferred"].includes(id)?3:id==="text-5.4-ties"?1:0,cur=0,issue=0,strong=0;
  sel.value=f;
  const opts=()=>d.pairs.filter(q=>f===1?!q.both.length:f===2?q.score===14:true)
    .sort((i,j)=>i.p.join().localeCompare(j.p.join()));
  function chosen(p){cur=opts().findIndex(q=>q.p.join()===p.join());}
  function draw(){
    const sim=f===3,q=sim?null:opts()[cur],step=sim?d.run[cur]:null,rows=[];
    const M=sim?step[1]:q.p.map((j,i)=>[i,j]),issues=sim?[]:strong?q.either:q.both;
    const eq=(p,r)=>p[0]===r[0]&&p[1]===r[1];
    const alert=sim?(M.some(e=>eq(e,step[0]))?[]:[step[0]]):issues.slice(issue,issue+1);
    $("pairMode").innerHTML=sim?"":["弱稳定","强稳定"].map((s,i)=>b("rule",i,s,strong===i)).join("");
    $("assignTabs").innerHTML=sim?"":b("preset",0,"教材方案",q.p.join()===a.book[0].join())+
      b("preset",1,"程序所得方案",q.p.join()===d.result.join());
    drawPairing({board:w,title:"心仪矩阵",M,alert,here:sim?[step[0]]:alert,X,Y,letters:"W"});
    tools.innerHTML=pairStep(cur,sim?d.run.length:opts().length,sim);
    const vis=$("jobRoute");
    vis.innerHTML="";
    if(sim){
      const [i,j]=step[0],old=cur&&d.run[cur-1][1].find(e=>e[1]===j);
      const result=alert.length?"拒绝":old?"改选":"暂时接受";
      rows.push(X(i)+" 向 "+Y(j)+" 提出请求　"+Y(j)+result,"当前匹配　"+M.length+" 对");
      if(cur===d.run.length-1)rows.push("弱稳定　总分　"+w.reduce((s,row,x)=>s+row[d.result[x]],0));
      tools.querySelectorAll("button")[1].disabled=cur===0;
      tools.querySelectorAll("button")[2].disabled=cur===d.run.length-1;
    }else{
      rows.push("总分　"+q.score+"　"+(issues.length?"不满足":"满足")+(strong?"强稳定":"弱稳定")+"条件");
      if(issues.length){
        const [i,j]=issues[issue],z=q.p.indexOf(j);
        vis.innerHTML=issues.map(([x,y],m)=>b("block",m,X(x)+" "+Y(y),m===issue)).join("");
        rows.push(q.both.some(e=>eq(e,[i,j]))?"双方都严格改善":"一方严格改善，另一方无差别",
          X(i)+"　"+w[i][q.p[i]]+" → "+w[i][j]+"　　 "+Y(j)+"　"+w[z][j]+" → "+w[i][j]);
      }
    }
    info.innerHTML=rows.map(s=>"<div>"+s+"</div>").join("");
    $("assignCaption").textContent="双方共用教材的同一张评分表，均以分数较高者为优。"+
      (sim?"圈出正在处理的请求，虚线表示拒绝。":issues.length?"选取上方的一对顶点，查看双方改配前后的评分。":"");
  }
  if(!f)chosen(a.book[0]);
  sel.onchange=()=>{f=+sel.value;cur=issue=strong=0;draw();};
  pairClick((k,v)=>{
    if(k==="rule"){strong=v;issue=0;}
    if(k==="block")issue=v;
    if(k==="step"){cur=v;issue=0;}
    if(k==="preset"){f=0;sel.value=f;chosen(v?d.result:a.book[0]);issue=0;}
    draw();
  });
  draw();
}

const listPensViews=new Map([
  ["problem-6.2.11",0],["text-6.2-quantifier",0],["text-6.2-twofour",0],
  ["text-6.2-listbound",0],["text-6.2-slots",0],["text-6.2-kernel",1],
  ["text-6.2-galvin",1],["text-6.2-prefer",1],["text-6.2-threepairs",1],
  ["def-6.2-p268-1",0],["def-6.2-p268-2",1],["def-6.2-p268-3",0],
  ["def-6.2-p268-4",1],["conj-6.2-list",1]
]);
function listPensPanel(){
  return '<figure class="viz" id="listPensPanel"><div id="lpView" class="vizBar"></div>'+
    '<div id="lpControls" class="vizBar"></div><div id="lpWork"><div id="lpPlot"></div><div id="lpGrid"></div></div>'+
    '<div id="lpStatus" aria-live="polite"></div><figcaption id="lpNote"></figcaption></figure>';
}
function initListPens(id){
  const data=db.listPens,ink=["var(--surface)","#046858","#a93f22","#334eb4","#853591","#906100"];
  const names=["x₁","x₂","y₁","y₂","y₃","y₄"],group=["x₁","x₂","x₃","y₁","y₂","y₃"];
  const v=e=>Math.floor(e/3),w=e=>e%3+3,tag=e=>group[v(e)]+group[w(e)];
  let edge=listPensViews.get(id),size=2,choices=[0,0],round=1,pick=2,ranks=false;
  const chip=(a,s="")=>'<b class="lpChip '+s+'" style="--lp:'+ink[a]+'">'+(a||"×")+'</b>';
  const mark=(x,y,name,a,blocked=false)=>'<g transform="translate('+x+','+y+')">'+
    '<circle r="21" stroke="'+(blocked?"var(--warn)":a?"var(--surface)":"var(--ink)")+
    '" fill="'+(a?ink[a]:blocked?"var(--gold)":"var(--surface)")+'"/><text fill="'+(a?"white":"var(--ink)")+'">'+name+'</text></g>';
  function vertex(){
    $("lpControls").innerHTML='<span>每张列表的颜色数</span>'+[2,3].map(k=>pairButton("lpnum",k,k,k===size)).join("");
    const lists=data.pairs.map(l=>size===3?l.concat(5):l),[a,b]=choices;
    const c=size===3?data.cases[3*a+b]:[lists[0][a],lists[1][b]];
    if(size===2) for(const row of lists.slice(2)) c.push(row.find(z=>z!==c[0]&&z!==c[1])||0);
    const stop=c.indexOf(0);
    let paths="",verts="",grid='<table><thead><tr><th></th><th>可选颜色</th><th>所选颜色</th></tr></thead><tbody>';
    data.points.forEach(([x,y],i)=>{
      if(i>=2) for(const [u,v] of data.points.slice(0,2))
        paths+='<path d="M'+x+' '+y+'L'+u+' '+v+'" stroke="'+(i===stop?"var(--warn)":"var(--minor)")+
          '" stroke-width="'+(i===stop?4:1.7)+'"/>';
      verts+=mark(x,y,names[i],c[i],i===stop);
      grid+='<tr'+(i===stop?' class="lpBlocked"':'')+'><th>'+names[i]+'</th><td>'+
        lists[i].map((z,j)=>i>=2?chip(z,c[0]===z||c[1]===z?"lpOff":""):
          '<button aria-label="'+names[i]+' · '+z+'" data-lpcolor="'+(3*i+j)+'" aria-pressed="'+
          (choices[i]===j)+'">'+chip(z)+'</button>').join("")+'</td><td>'+chip(c[i])+'</td></tr>';
    });
    $("lpPlot").innerHTML='<svg viewBox="0 0 360 300" role="img" aria-label="K₂,₄">'+paths+verts+'</svg>';
    $("lpGrid").innerHTML=grid+'</tbody></table>';
    $("lpStatus").textContent=stop>=0?names[stop]+" 无色可选。所选的两种颜色恰好用尽了这个顶点的列表。":"所有顶点都能染色。";
    $("lpNote").textContent="选择 x₁、x₂ 的颜色，查看 y₁ 至 y₄ 的列表中还有哪些颜色可用。划去的颜色已被邻点使用。";
  }
  const ready=e=>data.pens[e].includes(round)&&data.chosen[e]>=round;
  const fav=e=>data.chosen.findIndex((col,f)=>col===round&&(
    v(e)===v(f)&&data.rank[f]<data.rank[e]||w(e)===w(f)&&data.rank[f]>data.rank[e]));
  function edges(){
    $("lpControls").innerHTML=pairButton("lpround",(round+3)%5+1,"上一轮")+'<span>颜色 '+round+
      ' / 5</span>'+pairButton("lpround",round%5+1,"下一轮")+pairButton("lprank",0,"按编号查看",ranks);
    const pos=group.map((_,i)=>[i<3?42:318,40+(i%3)*110]);
    let dim="",lit="",labels="",grid='<table><thead><tr><th></th>'+group.slice(3).map(n=>'<th>'+n+'</th>').join("")+
      '</tr></thead><tbody>';
    const lose=ready(pick)&&data.chosen[pick]!==round,win=lose?fav(pick):-1;
    let count=0,used=0;
    data.chosen.forEach((c,e)=>{
      const live=c===round,[x,y]=pos[v(e)],[a,b]=pos[w(e)],row=e%3;
      if(live)count++;
      if(c<=round)used++;
      let line='<path d="M'+x+' '+y+'L'+a+' '+b+'" stroke="'+
        (c<=round?ink[c]:ready(e)?"var(--minor)":"var(--border)")+'" stroke-width="'+
        (live?6:pick===e?4:c<round?3:1.7)+'"'+(c>round&&ready(e)?' stroke-dasharray="6 5"':'')+'/>';
      if(live||e===pick)lit+=line;else dim+=line;
      if(row===0)grid+='<tr><th>'+group[v(e)]+'</th>';
      grid+='<td><button data-lpedge="'+e+'" aria-pressed="'+(pick===e)+'" aria-label="'+tag(e)+
        '" class="'+(live?"lpNow":c<round?"lpPast":ready(e)?"lpReady":"")+(win===e?" lpWin":"")+'">'+
        (ranks?'<strong>'+data.rank[e]+'</strong>':data.pens[e].map(t=>chip(t,
          c<=round&&c===t?"lpWin":(c<=round||t<round)?"lpOff":"")).join(""))+'</button></td>';
      if(row===2)grid+='</tr>';
    });
    pos.forEach(([x,y],i)=>{labels+=mark(x,y,group[i],0)});
    $("lpPlot").innerHTML='<svg role="img" aria-label="K₃,₃" viewBox="0 0 360 300">'+dim+lit+labels+'</svg>';
    $("lpGrid").innerHTML=grid+'</tbody></table><div class="lpKey">'+(ranks?"正常边染色的编号":
      '<span>候选边</span><span>选入匹配</span><span>已染色</span>')+'</div>';
    let why;
    if(lose)why=tag(pick)+" → "+tag(win)+"　"+(v(pick)===v(win)?"左端点相同，编号较小者优先。":"右端点相同，编号较大者优先。");
    else why=tag(pick)+"　"+(data.chosen[pick]===round?"选入匹配":data.chosen[pick]<round?"已染色":"这条边的列表中没有当前颜色。");
    $("lpStatus").innerHTML='<div>选入匹配 '+count+' 条边　已染色 '+used+' / 9</div><div>'+why+'</div>';
    $("lpNote").textContent="每个格子对应一条边。点选格子可查看这条边在本轮的选择依据。加粗的边构成本轮所选的匹配。候选边中未选的每条边都指向本轮所选的一条边。";
  }
  function draw(){
    $("lpView").innerHTML=pairButton("lptype",0,"K₂,₄ · 点染色",!edge)+pairButton("lptype",1,"K₃,₃ · 边染色",edge===1);
    edge?edges():vertex();
  }
  $("listPensPanel").onclick=e=>{
    const el=e.target.closest("button");if(!el)return;
    const d=el.dataset;
    if("lptype" in d)edge=+d.lptype;
    if("lpnum" in d){size=+d.lpnum;choices=choices.map(i=>i<size?i:0)}
    if("lpcolor" in d)choices[Math.floor(+d.lpcolor/3)]=+d.lpcolor%3;
    if("lpedge" in d)pick=+d.lpedge;
    if("lprank" in d)ranks=!ranks;
    if("lpround" in d){
      round=+d.lpround;
      pick=data.chosen.findIndex((c,e)=>ready(e)&&c>round);
      if(pick<0)pick=data.chosen.indexOf(round);
    }
    draw();
    const key=Object.keys(d)[0],focus=$("listPensPanel").querySelector('[data-'+key+'="'+d[key]+'"]');
    if(focus)focus.focus({preventScroll:true});
  };
  draw();
}

const atlasViews=new Map([
  ["text-6.2-figure69",0],["def-6.2-p266-1",0],["problem-6.2.3",0],
  ["text-6.2-attach",1],["text-6.2-score",1],["text-6.2-lookup",1],
  ["text-6.2-overfull",0],["text-6.2-figure610",2]
]);
function atlasPanel(){
  return '<figure class="viz" id="atlasPanel"><div class="vizBar" id="atModes"></div>'+
    '<div class="vizBar" id="atFilter"></div><div class="vizBar" id="atRows"></div>'+
    '<div id="atWork"><div id="atPicture"></div><div id="atMatrix"></div></div>'+
    '<div id="atPens" class="vizBar"></div><div id="atNumber" aria-live="polite"></div>'+
    '<div id="atBound"></div><figcaption id="atHint"></figcaption></figure>';
}
function initAtlas(id){
  const {cards,plane}=db.atlas,panel=$("atlasPanel"),fig=cards.filter(g=>g.k>g.d);
  const dark=matchMedia("(prefers-color-scheme:dark)").matches;
  const ink=dark?["var(--minor)","#65d9be","#ffa384","#9fabff","#e69cea","#f6cd6b","#7ecffa"]:
    ["var(--minor)","#007360","#be431e","#384bb4","#883589","#926000","#096393"];
  const list=n=>Array.from({length:n},(_,i)=>i);
  let mode=atlasViews.get(id),order=0,kind=0,idx=mode===2?1:mode===1?23:id==="text-6.2-overfull"?6:0;
  let chosen=0,point=-1,base=null,adj=[],changed=false;
  const cls=k=>k===1?"第一类图":"第二类图";
  const category=g=>g.k===g.d?1:2;
  const rows=()=>mode===0?fig:mode===2?plane:cards.filter(g=>(!order||g.key[0]===order)&&(!kind||category(g)===kind));
  function load(){
    const group=rows();
    idx=(idx+group.length)%group.length;
    base=group[idx];
    if(mode===2){
      adj=base.points.map(()=>base.points.map(()=>0));
      for(const [i,j,c] of base.edges)adj[i][j]=adj[j][i]=c;
    }else adj=base.table.map(r=>r.map(Number));
    chosen=0;point=-1;changed=false;
    draw();
  }
  function identify(){
    const n=adj.length,items=list(n),degrees=adj.map(r=>r.filter(Boolean).length);
    const reach=new Set([0]);
    for(const i of reach)for(const j of items)if(adj[i][j])reach.add(j);
    if(reach.size<n)return null;
    let key=0;
    for(const i of items)for(const j of items)if(adj[i][j]){
      const pairs=items.filter(x=>adj[i][x]&&adj[j][x]).length;
      key+=(1+degrees[i]+degrees[j]+2*pairs)**2;
    }
    const g=cards.find(t=>t.key[0]===n&&t.key[1]===key);
    const p=[];
    function match(i){
      if(i===n)return true;
      for(const j of items){
        if(p.includes(j)||g.table[j].filter(Boolean).length!==degrees[i])continue;
        if(!p.every((y,x)=>Boolean(g.table[j][y])===Boolean(adj[i][x])))continue;
        p.push(j);
        if(match(i+1))return true;
        p.pop();
      }
      return false;
    }
    if(!g||!match(0))return null;
    return {g,permutation:p,table:p.map(i=>p.map(j=>g.table[i][j]))};
  }
  function positions(n){
    if(mode===2)return base.points;
    if(mode===0&&n===6)return [[170,95],[290,174],[245,313],[95,313],[50,174],[170,26]];
    if(n===1)return [[170,170]];
    return list(n).map(i=>{
      const a=2*Math.PI*i/n-(n===2?Math.PI/2:0);
      return [170+143*Math.sin(a),170-143*Math.cos(a)];
    });
  }
  function draw(){
    const n=adj.length,group=rows(),items=list(n),grid=mode===2,fix=grid?null:identify();
    const connected=grid||!!fix,t=grid?adj:(fix?fix.table:adj),p=positions(n);
    const ds=t.map(r=>r.filter(Boolean).length),d=Math.max(...ds),k=grid?idx+3:(fix?fix.g.k:0),
      m=ds.reduce((a,b)=>a+b,0)/2,r=Math.floor((n-1)/2),over=k>d;
    const block=items.filter(i=>over?(grid||fix.permutation[i]<=2*r):ds[i]===d);
    $("atModes").innerHTML=["图 6.9","连通简单图","图 6.10"].map((s,i)=>pairButton("atmode",i,s,mode===i)).join("");
    const count=g=>g.key[0]===order;
    $("atFilter").innerHTML=mode===1?'<select aria-label="阶" id="atOrder">'+
      list(7).map(x=>'<option value="'+x+'"'+(order===x?" selected":"")+'>'+(x?x+" 阶":"全部阶数")+'</option>').join("")+
      '</select><select id="atKind" aria-label="图的类别">'+["全部","第一类图","第二类图"].map((s,i)=>
        '<option value="'+i+'"'+(kind===i?" selected":"")+
        (i&&order&&!cards.some(g=>count(g)&&category(g)===i)?" disabled":"")+'>'+s+'</option>').join("")+"</select>":"";
    $("atRows").innerHTML=pairButton("atnav",-1,"前一个")+'<select aria-label="同构类" id="atIndex">'+group.map((g,i)=>
      '<option value="'+i+'"'+(i===idx?" selected":"")+'>'+(grid?"Δ = "+(i+2):"第 "+(i+1)+" 个，共 "+group.length+" 个")+'</option>').join("")+
      '</select>'+pairButton("atnav",1,"后一个")+(changed?pairButton("atreset",0,"恢复原图"):"");
    let dim="",lit="",labels="",within=0;
    for(const i of items){
      const [x,y]=p[i];
      const live=point===i,spot=connected&&block.includes(i),marked=chosen===0||t[i].includes(chosen);
      const fill=live?"var(--accent)":spot?(over?"var(--gold)":"var(--tint)"):"var(--surface)";
      const stroke=live?"var(--accent)":spot&&over?"var(--warn)":"var(--ink)";
      const size=grid&&idx===3?13:17;
      labels+='<g '+(grid?'':'data-atpt="'+i+'" tabindex="0" role="button" aria-pressed="'+live+'"')+
        ' aria-label="顶点 '+(i+1)+'" opacity="'+(marked?1:.6)+'"><circle cx="'+x+'" cy="'+y+'" r="'+size+
        '" fill="'+fill+'" stroke="'+stroke+'" stroke-width="'+(spot?2.7:1.6)+'"/>'+
        '<text x="'+x+'" y="'+y+'" dy=".34em" fill="'+(live?"var(--surface)":"var(--ink)")+'">'+(i+1)+'</text></g>';
      for(let j=i+1;j<n;j++)if(t[i][j]){
        if(block.includes(i)&&block.includes(j))within++;
        const c=connected?t[i][j]:0,active=!chosen||chosen===c;
        const line='<path data-hue="'+c+'" d="M'+x+' '+y+'L'+p[j].join(" ")+'" stroke="'+
          (active?ink[c]:"var(--border)")+'" stroke-width="'+(active?chosen?6:3.5:2)+'"/>';
        if(active)lit+=line;else dim+=line;
      }
    }
    $("atPicture").innerHTML='<svg role="group" aria-label="'+n+' 阶图" viewBox="0 0 340 '+(grid?295:340)+'">'+dim+lit+labels+'</svg>';
    const targets=items.map(i=>'<th>'+(i+1)+'</th>').join("");
    $("atMatrix").innerHTML='<table aria-label="边染色表"><thead><tr><th></th>'+targets+'</tr></thead><tbody>'+
      items.map(i=>'<tr><th>'+(i+1)+'</th>'+items.map(j=>{
        if(i===j)return '<td class="atDiag"></td>';
        const c=t[i][j],s=c?(connected?c:"·"):"";
        const inside=c&&(!chosen||c===chosen);
        const cell='<span style="background:'+(inside?ink[connected?c:0]:"transparent")+';color:'+
          (inside?(dark?"#132127":"#fff"):"var(--minor)")+'">'+s+'</span>';
        return '<td>'+(grid?cell:'<button aria-label="'+(c?"删去":"添加")+'边 '+(i+1)+' '+(j+1)+'" data-atpair="'+i+'-'+j+'">'+cell+'</button>')+'</td>';
      }).join("")+'</tr>').join("")+'</tbody></table>';
    $("atPens").innerHTML=!k?"":list(k+1).map(i=>pairButton("atpen",i,i?
      '<i style="background:'+ink[i]+'"></i>'+i:"全部颜色",i===chosen)).join("");
    $("atNumber").innerHTML='<b>'+(changed?"已修改　":"")+(connected?cls(over?2:1):"图已不连通")+'</b><span>'+n+' 个顶点</span><span>'+
      m+' 条边</span><span>Δ = '+d+'</span>'+(connected?'<span>χ′ = '+k+'</span>':"")+
      (fix?'<span>平方和 '+fix.g.key[1]+'</span>':"");
    $("atBound").textContent=!connected?"再加边使图连通，即可重新查表。":!m?"平凡图没有边，无需染色。":
      over?"每种颜色至多染其中 "+r+" 条边，"+d+" 种颜色至多染 "+(r*d)+" 条边，而这 "+block.length+" 个顶点间有 "+within+" 条边。":
      "最大度顶点关联的 "+d+" 条边须染上不同的颜色。";
    $("atHint").textContent=(grid?"平面表示中各顶点的位置由整数坐标给出。":"依次选取两个不同顶点，或点选表格中的一格，可在两点之间加边或删边。")+
      (connected&&m?"有底色的顶点给出下界。表中数字为边的颜色编号，空格表示没有边。点选一种颜色，可查看对应的匹配。":"");
  }
  function toggle(i,j){
    adj[i][j]=adj[j][i]=adj[i][j]?0:1;
    changed=adj.some((row,x)=>row.some((v,y)=>Boolean(v)!==Boolean(base.table[x][y])));
    chosen=0;point=-1;draw();
  }
  panel.onchange=e=>{
    if(e.target.id==="atIndex")idx=Number(e.target.value);
    else if(e.target.id==="atOrder"){order=Number(e.target.value);if(!rows().length)kind=0;idx=0}
    else if(e.target.id==="atKind"){kind=Number(e.target.value);idx=0}
    else return;
    const key=e.target.id;
    load();$(key).focus({preventScroll:true});
  };
  panel.onclick=e=>{
    const a=e.target.closest("button,[data-atpt]");
    if(!a)return;
    const b=a.dataset;
    if("atmode" in b){mode=+b.atmode;order=0;kind=0;idx=mode===2?1:0;load()}
    else if("atnav" in b){idx+=+b.atnav;load()}
    else if("atpen" in b){chosen=+b.atpen;draw()}
    else if("atreset" in b)load();
    else if("atpair" in b)toggle(...b.atpair.split("-").map(Number));
    else if("atpt" in b){
      const i=+b.atpt;
      if(point>=0&&point!==i)toggle(point,i);
      else{point=point===i?-1:i;draw()}
    }
    if(e.detail===0){
      const key=Object.keys(b)[0];
      panel.querySelector('[data-'+key+'="'+b[key]+'"]')?.focus({preventScroll:true});
    }
  };
  panel.onkeydown=e=>{
    if(e.target.matches("[data-atpt]")&&["Enter"," "].includes(e.key)){
      e.preventDefault();e.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  };
  load();
}

const raceViews=new Map([["text-6.2-limit",0],["text-6.2-race",0],["text-6.2-ties",1],["text-6.2-unique",1]]);
function racePanel(){
  return '<figure class="viz" id="racePanel"><div class="vizBar" id="rcModes"></div>'+
    '<div class="vizBar" id="rcSteps"></div><div id="rcWork"><div id="rcPlot"></div>'+
    '<div id="rcScores"></div></div><div id="rcSummary" aria-live="polite"></div>'+
    '<div id="rcReason"></div><figcaption>点选顶点可查看它的关联边。粗线表示补入的边。</figcaption></figure>';
}
function initRace(id){
  const data=db.race,names=["10 圈","三角形与 7 个孤立点"],panel=$("racePanel");
  let mode=raceViews.get(id),step=2,selected=-1;
  function draw(){
    const {links,degree}=data[mode][step],old=data[mode][0],t=step*2;
    const points=degree.map((_,i)=>[155+126*Math.sin(i*Math.PI/5),155-126*Math.cos(i*Math.PI/5)]);
    const peak=Math.max(...degree),next=Math.max(...degree.slice(1)),gap=peak-next;
    $("rcModes").innerHTML=names.map((n,i)=>pairButton("rcmode",i,n,i===mode)).join("");
    $("rcSteps").innerHTML="补边数 "+[0,1,2,3].map(i=>pairButton("rcstep",i,i?2*i:"原图",i===step)).join("");
    const edges=links.map(([x,y],i)=>{
      const added=i>=old.links.length;
      const dim=selected!==-1&&x!==selected&&y!==selected;
      return '<path d="M'+points[x].join(" ")+' L'+points[y].join(" ")+'" stroke="'+
        (added?"var(--accent)":"var(--minor)")+'" stroke-width="'+(added?5:2)+'" opacity="'+(dim ? .16 : 1)+'"/>';
    });
    const nodes=points.map(([x,y],i)=>{
      const active=i===selected;
      return '<g data-rcnode="'+i+'" transform="translate('+x+' '+y+')"><circle r="16" stroke-width="2" stroke="'+
        (active?"var(--warn)":"var(--accent)")+'" fill="'+(active?"var(--gold)":i?"var(--surface)":"var(--accent)")+'"/>'+
        '<text y="5" fill="'+(active||i?"var(--ink)":"var(--surface)")+'">'+i+'</text></g>';
    });
    $("rcPlot").innerHTML='<svg viewBox="0 0 310 310" role="img" aria-label="'+names[mode]+'，补边数 '+t+'">'+edges.join("")+nodes.join("")+'</svg>';
    $("rcScores").innerHTML='<div><span>顶点</span><span>度</span></div>'+degree.map((d,i)=>{
      const label="顶点 "+i+"，度 "+d;
      return '<button data-rcnode="'+i+'" aria-pressed="'+(selected===i)+'" aria-label="'+label+'"><span>'+i+'</span>'+
        '<span class="rcRail"><i style="width:'+old.degree[i]*12.5+'%"></i><b style="width:'+(d-old.degree[i])*12.5+'%"></b></span>'+
        '<strong>'+d+'</strong></button>';
    }).join("");
    $("rcSummary").innerHTML=[["最大度",peak],["次大度",next],["差",gap]].map(([k,n])=>'<span>'+k+' <b>'+n+'</b></span>').join("");
    $("rcReason").textContent=t?"最大度点只有 0。其余顶点的度最大为 "+next+"。差为 "+gap+"，所补边数为偶数，故补了 "+t+" 条边。":"有多个最大度点。";
  }
  panel.addEventListener("click",e=>{
    const el=e.target.closest("[data-rcmode],[data-rcstep],[data-rcnode]");
    if(!el)return;
    const {rcmode,rcstep,rcnode}=el.dataset;
    if(rcmode!=null){mode=+rcmode;selected=-1;}
    if(rcstep!=null)step=+rcstep;
    if(rcnode!=null)selected=selected===+rcnode?-1:+rcnode;
    const key=rcmode!=null?"rcmode":rcstep!=null?"rcstep":"rcnode";
    draw();
    if(e.detail===0)panel.querySelector('button[data-'+key+'="'+el.dataset[key]+'"]').focus({preventScroll:true});
  });
  draw();
}

const taitViews=new Map([["thm-6.3",0],["text-6.3-figure612",0],["text-6.3-bits",0],
  ["text-6.3-unique",0],["text-6.3-cyclecover",1],["text-6.3-twocuts",2]]);
function taitPanel(){
  return '<figure class="viz" id="taitPanel"><div id="taSteps" class="vizBar"></div>'+
    '<div id="taModes" class="vizBar"></div><div id="taWork"><div id="taPlot"></div>'+
    '<div id="taSide"><div id="taEdgeKeys"></div><div id="taEquation" aria-live="polite"></div>'+
    '<div id="taExplain"></div></div></div><figcaption>图 6.12(b)　外部面的颜色固定为 00。'+
    '选一条边，查看两侧的面色如何确定边色。</figcaption></figure>';
}
function initTait(id){
  const {points,edges,samples,text}=db.tait,initial=samples.findIndex(s=>s.faces.join()===text.join());
  const pens=["#163944","#975200","#1857aa","#872f64"],fills=["#eaf0ec","#ffdf99","#b5dcff","#f2c2d8"];
  const tags=[[150,-9],[150,56],[239,142],[150,231],[61,142],[152,146]];
  const bits=n=>n.toString(2).padStart(2,"0"),panel=$("taitPanel");
  let row=initial,mode=taitViews.get(id),edge=8;
  function draw(){
    const {faces,lines}=samples[row],n=samples.length,[,,f,g]=edges[edge],mask=[3,2,1][mode];
    const value=k=>mode?+Boolean(k&mask):k,show=k=>mode?String(value(k)):bits(k);
    $("taSteps").innerHTML=pairButton("tarow",initial,"教材染色",row===initial)+
      pairButton("taprev",0,"上一种")+'<span>'+(row+1)+' / '+n+'</span>'+pairButton("tanext",0,"下一种");
    $("taModes").innerHTML=["面色与边色","第一个坐标","第二个坐标"].map((m,i)=>pairButton("tamode",i,m,mode===i)).join("");
    const face=k=>fills[mode?value(faces[k])*2:faces[k]];
    const rims=faces.map((c,i)=>{
      if(!i)return '<rect x="-4" y="-27" width="308" height="321" rx="13" fill="'+face(i)+'"/>';
      const quad=i===5?[4,5,6,7]:[i-1,i%4,i%4+4,i+3];
      return '<polygon points="'+quad.map(v=>points[v].join(",")).join(" ")+'" fill="'+face(i)+'"/>';
    });
    const labels=tags.map(([x,y],i)=>{
      const selected=f===i||g===i;
      return '<g transform="translate('+x+' '+y+')">'+(selected?
        '<rect x="-20" y="-13" width="40" height="26" rx="7" fill="white" stroke="#163944" stroke-width="1.6"/>':"")+
        '<text y="6" fill="#19343a">'+show(faces[i])+'</text></g>';
    });
    const strokes=edges.map(([i,j],e)=>{
      const [x,y]=points[i],[a,b]=points[j],on=!!(lines[e]&mask),ink=mode?(on?"#12545c":"#768987"):pens[lines[e]];
      const path=' d="M'+x+' '+y+'L'+a+' '+b+'"',selected=e===edge;
      return '<g data-taedge="'+e+'"><path'+path+' stroke="transparent" stroke-width="25"/>'+
        (selected?'<path'+path+' stroke="#162e35" stroke-width="11"/><path'+path+' stroke="white" stroke-width="8"/>':"")+
        '<path'+path+' stroke="'+ink+'" stroke-width="'+(on?4.5:1.7)+'" '+(on?"":' stroke-dasharray="5 4"')+'/>'+
        '<circle cx="'+((x+a)/2)+'" cy="'+((y+b)/2)+'" r="13" fill="transparent"/>'+
        (!mode||selected?'<g transform="translate('+((x+a)/2)+' '+((y+b)/2)+')"><circle r="11" fill="'+ink+
        '" stroke="white" stroke-width="'+(selected?2:1)+'"/><text y="5" style="font-size:15px" fill="white">'+value(lines[e])+'</text></g>':"")+'</g>';
    });
    const nodes=points.map(([x,y])=>'<circle cx="'+x+'" cy="'+y+'" r="6" fill="white" stroke="#17343c" stroke-width="2.5"/>');
    $("taPlot").innerHTML='<svg viewBox="-4 -27 308 321" role="img" aria-label="图 6.12(b)">'+
      [...rims,...labels,...strokes,...nodes].join("")+'</svg>';
    $("taEdgeKeys").innerHTML='<div>所选的边</div><div class="vizBar">'+edges.map((_,i)=>
      pairButton("taedge",i,"e"+(i+1),edge===i)).join("")+'</div>';
    const chip=i=>'<b style="background:'+face(i)+'">'+show(faces[i])+'</b>';
    $("taEquation").innerHTML='<div>面色逐位模 2 相加</div><div>'+chip(f)+' ⊕ '+chip(g)+' = <b style="color:white;background:'+
      (mode?"#12545c":pens[lines[edge]])+'">'+show(lines[edge])+'</b></div>';
    $("taExplain").textContent=mode?"加粗的 "+lines.filter(k=>k&mask).length+" 条边构成一个偶度子图。"+
      "所选边两侧的面色在这一位上取值"+(value(lines[edge])?"不同。":"相同。"):
      "边色 "+lines[edge]+"　两个坐标中至少有一个不同。";
  }
  panel.onclick=e=>{
    const t=e.target.closest("button,[data-taedge]");if(!t)return;
    const [k,s]=Object.entries(t.dataset)[0],v=+s,focus=document.activeElement===t;
    if(k==="tarow")row=v;
    if(k==="tamode")mode=v;
    if(k==="taedge")edge=v;
    if(k==="taprev"||k==="tanext")row=(row+(k==="taprev"?-1:1)+samples.length)%samples.length;
    draw();
    if(focus)panel.querySelector('button[data-'+k+'="'+s+'"]')?.focus({preventScroll:true});
  };
  draw();
}

const auditViews=new Map([["text-6.3-heawood",1],["text-6.3-component",1],["text-6.3-interference",1],
  ["def-6.3-p273-3",0],["def-6.3-p273-2",2],["problem-6.3.7",0]]);
function auditPanel(){
  return '<figure class="viz" id="auditPanel"><div class="vizBar" id="kaNames"></div>'+
    '<div class="vizBar" id="kaSteps"></div><div id="kaWork"><div id="kaPlot" tabindex="0"></div>'+
    '<div id="kaRead"><div id="kaTabs"></div><div id="kaRing"></div></div></div>'+
    '<div id="kaStatus" aria-live="polite"></div><figcaption>图 6.16　圆内的数字表示颜色。'+
    '选取一个顶点，查看换色前后的颜色。</figcaption></figure>';
}
function initAudit(id){
  const names=["Soifer 图","Heawood 图","Fritsch 图"],pens=["#fff","#16558e","#943550","#14634f","#854600"];
  const title=["初始染色","交换 1、4","交换 1、3","第一次换色","按原分支同时换色","重新找分支","完整的 4 染色"];
  let index=auditViews.get(id),step=4,pick=-1,large=false;
  function draw(){
    const data=db.audit[index],{points,edges,neighbors,rows,chains,center,conflict}=data,c=rows[step];
    const faulty=step===4,prev=step===5?rows[3]:rows[0];
    const branch=step===0||step===6?[]:step===4?[chains[2],chains[3]]:[chains[[0,0,1,2,0,4][step]]];
    const sub=["₁","₂","₃","₄","₅"],key=i=>neighbors.includes(i)?"u"+sub[neighbors.indexOf(i)]:
      center===i?"u":i===edges[conflict][0]?"y":i===edges[conflict][1]?"x":"v"+(i+1);
    const node=i=>'<b class="kaColor" style="background:'+pens[i]+'">'+(i||"–")+'</b>';
    $("kaNames").innerHTML=names.map((s,i)=>pairButton("kaindex",i,s,index===i)).join("");
    $("kaSteps").innerHTML=pairButton("kastep",-1,"上一步")+'<span>'+(step+1)+' / 7</span>'+
      pairButton("kastep",1,"下一步")+pairButton("kazoom",0,large?"还原":"放大",large);
    $("kaTabs").innerHTML=title.map((text,i)=>pairButton("kashow",i,text,step===i)).join("");
    $("kaRing").innerHTML='<div>邻点的颜色</div><div>'+neighbors.map(i=>'<button data-kanode="'+i+
      '" aria-pressed="'+(i===pick)+'">'+key(i)+node(c[i])+'</button>').join("")+'</div>';
    const scale=560/Math.max(...points.flat()),p=points.map(([x,y])=>[x*scale+26,y*scale+26]),radius=index===1?14:22;
    const height=Math.max(...p.map(([x,y])=>y))+26;
    const bars=edges.map(([v,w],i)=>{
      const chain=branch.findIndex(a=>a.includes(v)&&a.includes(w));
      const error=faulty&&i===conflict;
      const stroke=error?"#e33535":chain===0?"var(--accent)":chain===1?"var(--warn)":"var(--minor)";
      return '<path d="M'+p[v].join(" ")+"L"+p[w].join(" ")+'" stroke="'+stroke+'" stroke-width="'+
        (error?9:chain!==-1?6:2.3)+'" opacity="'+(chain===-1&&!error ? .65 : 1)+'"'+(error?' class="kaBad"':'')+'/>';
    });
    const dots=p.map(([x,y],i)=>{
      const active=i===pick||faulty&&edges[conflict].includes(i);
      return '<g data-kanode="'+i+'" transform="translate('+x+' '+y+')"><title>'+key(i)+'</title>'+
        (active?'<circle r="'+(radius+4)+'" fill="none" stroke="'+(i===pick?"var(--accent)":"#e33535")+'" stroke-width="3"/>':"")+
        '<circle r="'+radius+'" stroke="'+(c[i]?"var(--surface)":"#233e44")+'" stroke-width="2" fill="'+pens[c[i]]+'"/>'+
        '<text fill="'+(c[i]?"white":"#143339")+'" y="'+(radius*.48)+'" style="font-size:'+radius*1.41+'px">'+(c[i]||"u")+'</text></g>';
    });
    $("kaPlot").classList.toggle("kaLarge",large);
    $("kaPlot").innerHTML='<svg viewBox="0 0 612 '+height+'" role="img" aria-label="'+names[index]+'">'+bars.join("")+dots.join("")+'</svg>';
    const info=["邻点用尽四种颜色。","只在含 u₂ 的分支中换色，仍未腾出颜色。",
      "只在含 u₂ 的分支中换色，仍未腾出颜色。","在含 u₁ 的分支中交换 2、4，u₃ 仍用颜色 2。",
      "按原染色确定两个分支并同时换色，红线所示边的两端均为颜色 2。",
      "按第一次换色的结果，在含 u₃ 的新分支内交换 2、3。"+(index===1?"此时 u₅ 改用颜色 2，仍无法给 u 染色。":"此时可给 u 染颜色 2。"),
      "这里另给出全图的一种正常点 4 染色。"];
    $("kaStatus").classList.toggle("kaWarn",faulty);
    $("kaStatus").innerHTML=(pick<0?"":'<div>顶点 '+key(pick)+'　'+node(prev[pick])+' → '+node(c[pick])+'</div>')+
      (step===4?'<b>两端同色的边 xy</b>　':"")+info[step];
  }
  $("auditPanel").onclick=e=>{
    const t=e.target.closest("button,[data-kanode]");if(!t)return;
    const [k,s]=Object.entries(t.dataset)[0],v=+s,focused=t===document.activeElement;
    if(k==="kaindex"){index=v;pick=-1;large=false;}
    if(k==="kastep")step=(step+v+7)%7;
    if(k==="kashow")step=v;
    if(k==="kanode")pick=v===pick?-1:v;
    if(k==="kazoom")large=!large;
    draw();
    if(k==="kazoom"){
      const box=$("kaPlot");box.scrollLeft=(box.scrollWidth-box.clientWidth)/2;
    }
    if(focused)$("auditPanel").querySelector('button[data-'+k+'="'+s+'"]')?.focus({preventScroll:true});
  };
  draw();
}

const rimInkViews=new Map([["text-6.3-figure614",0],["def-6.3-p271-1",0],["def-6.3-p271-2",0],
  ["text-6.3-available",2],["text-6.3-fourbelt",2],["problem-6.3.8",0],["text-6.3-ring",1],
  ["def-6.3-p273-1",2],["text-6.3-reducible",1],["text-6.3-criterion",3]]);
function rimInkPanel(){
  return '<figure class="viz" id="rimInkPanel"><div id="riTypes" class="vizBar"></div>'+
    '<div id="riModes" class="vizBar"></div><div id="riWork"><div id="riPlot"></div>'+
    '<div id="riNotes" aria-live="polite"><div id="riStats"></div><div id="riNav" class="vizBar"></div>'+
    '<div id="riFree" class="vizBar"></div><div id="riHelp"></div></div></div>'+
    '<figcaption>图 6.14　圆内数字表示颜色，空心点表示尚未染色的中心。</figcaption></figure>';
}
function initRimInk(id){
  const panel=$("rimInkPanel"),inks=["var(--ink)","#195646","#974c03","#1a52a0","#872f64"],
    fills=["var(--surface)","#cdf0dc","#ffdf99","#b5dcff","#f2c2d8"];
  let type=rimInkViews.get(id),mode=0,row=0,ink=0;
  function draw(){
    const items=db.rimInk[type],full=items.filter(c=>!c.free.length),ok=items.length-full.length;
    if(!full.length&&mode===2)mode=0;
    const rows=mode===0?items:mode===1?items.filter(c=>c.free.length):full;
    const n=rows.length,{rim,free}=rows[row],m=rim.length;
    $("riTypes").innerHTML=[..."OPQR"].map((s,j)=>pairButton("riform",j,s,j===type)).join("");
    $("riModes").innerHTML=["全部","可以直接染色","用尽四种颜色"].map((s,i)=>
      i===2&&!full.length?"":pairButton("rimode",i,s+" ("+[items.length,ok,full.length][i]+")",mode===i)).join("");
    $("riStats").innerHTML="共 <b>"+items.length+"</b> 种边界染色，其中 <b>"+full.length+"</b> 种用尽四种颜色。";
    $("riNav").innerHTML=pairButton("ridir",-1,"上一种")+'<span>'+(row+1)+' / '+n+'</span>'+pairButton("ridir",1,"下一种");
    $("riHelp").textContent=free.length?"选一种边界上未出现的颜色给 u 染色。":"边界上已有四种颜色。若要给 u 染色，必须先改变边界染色。";
    $("riFree").innerHTML=free.length?'<span>中心 u</span>'+[0,...free].map(c=>
      pairButton("riink",c,c||"暂不染色",c===ink)).join(""):"";
    const coords=rim.map((_,i)=>{
      const a=2*Math.PI*i/m-(m===2?Math.PI:m===4?Math.PI*0.75:Math.PI/2);
      return [150+113*Math.cos(a),150+113*Math.sin(a)];
    });
    const bounds=m===2?"0 62 300 176":m===3?"0 0 300 245":m===4?"18 18 264 264":"0 0 300 280";
    const node=([x,y],c)=>'<g><circle cx="'+x+'" cy="'+y+'" r="20" stroke="'+inks[c]+'" stroke-width="2.3" fill="'+fills[c]+'"/>'+
      '<text x="'+x+'" y="'+(y+6)+'" fill="'+inks[c]+'">'+(c||'u')+'</text></g>';
    const ring=m===2?'<path d="M37 150Q150 24 263 150Q150 276 37 150Z"/>':'<polygon points="'+coords.join(" ")+'"/>';
    $("riPlot").innerHTML='<svg role="img" aria-label="构形 '+"OPQR"[type]+'　边界染色 '+rim.join("、")+'　中心 u '+(ink||"暂不染色")+'" viewBox="'+bounds+'">'+
      '<g fill="none" stroke="var(--minor)" stroke-width="2.7">'+ring+
      coords.map(p=>'<path d="M150 150L'+p+'"/>').join("")+'</g>'+node([150,150],ink)+coords.map((p,i)=>node(p,rim[i])).join("")+'</svg>';
  }
  panel.addEventListener("click",e=>{
    const el=e.target.closest("button");if(!el)return;
    const {riform,rimode,ridir,riink}=el.dataset;
    if(riform!=null){type=+riform;mode=0;row=0;}
    if(rimode!=null){mode=+rimode;row=0;}
    if(ridir!=null){
      const n=db.rimInk[type].filter(c=>!mode||Boolean(c.free.length)===(mode===1)).length;
      row=(row+n+Number(ridir))%n;
    }
    ink=riink==null?0:+riink;
    const key=Object.keys(el.dataset)[0];draw();
    if(e.detail===0)panel.querySelector('button[data-'+key+'="'+el.dataset[key]+'"]')?.focus({preventScroll:true});
  });
  draw();
}

const inkFlowViews=new Map([
  ["problem-6.3.2",-1],["text-6.3-cubes",-1],["text-6.4-figure618",0],["eq-6.4.3",0],
  ["prop-6.4.2",0],["prop-6.4.8",1],["text-6.4-figure622",1],["problem-6.4.4",3],
  ["text-6.4-figure623",4],["thm-6.4.6",4],["text-6.4-figure624",5],["conj-6.4.1",5],["text-6.4-summands",8],["text-6.4-liftpair",8],
  ["problem-6.4.2",6],["problem-6.4.6",8],["problem-6.4.7",8]]);
function inkFlowPanel(){
  return '<figure class="viz" id="inkFlowPanel"><div id="ifModes" class="vizBar"></div>'+
    '<div id="ifWork"><div id="ifPlot"></div><div id="ifStudy">'+
    '<div id="ifNav" class="vizBar"></div><div id="ifReport" aria-live="polite"></div>'+
    '<div id="ifKeys" class="vizBar"></div></div></div><figcaption id="ifGuide"></figcaption></figure>';
}
function initInkFlow(id){
  const panel=$("inkFlowPanel"),d=db.inkFlow,cubes=inkFlowViews.get(id)<0,
    titles=["图 6.18","图 6.22(a)","图 6.22(b)","图 6.22(c)","图 6.23","图 6.24"],
    tags=["正向与反向","正 4 流 f","辅助 2 流 f′","3 流 (f+f′)/2","边 3 染色","Petersen 图的正 5 流","2 流 f","3 流 g","f + 2g","3f + g"],
    parts=[[0,1,5,4],[1,8,2,6,5],[2,3,7,6],[3,0,4,7],[4,5,6,7]],
    regions=[...parts,...parts.map(p=>p.map(v=>v+9)),[8,1,0,3,2,8,17,11,12,9,10,17]],
    fills=["#d3eee7","#ffdfa8","#d2e0ff","#ffdfa8","#d2e0ff","#d3eee7"],
    stroke=["var(--minor)","#ac3168","#b46406","#2467b3"],hot="var(--accent)",
    vertex=i=>"x"+String(i+1).split("").map(c=>"₀₁₂₃₄₅₆₇₈₉"[+c]).join(""),
    fmt=n=>String(n).replace("-","−");
  let step=Math.max(0,inkFlowViews.get(id)),pick=cubes?1:0,flips=new Set();
  const text=(x,y,s,c="var(--ink)",size=17)=>'<text x="'+x+'" y="'+y+'" font-size="'+size+'" fill="'+c+'">'+s+'</text>';
  const dot=([x,y],r,c,b="none")=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+c+'" stroke="'+b+'" stroke-width="2"/>';
  function edge([x,y],[a,b],c,w,r,arrow=true,dash=false){
    const l=Math.hypot(a-x,b-y),u=(a-x)/l,v=(b-y)/l,t=a-u*r,z=b-v*r;
    return '<path d="M'+x+' '+y+'L'+t+' '+z+'" stroke="'+c+'" stroke-width="'+w+'"'+(dash?' stroke-dasharray="6 4"':'')+'/>'+
      (arrow?'<path fill="'+c+'" d="M'+t+' '+z+'l'+(-11*u+4.8*v)+' '+(-11*v-4.8*u)+'l'+(-9.6*v)+' '+(9.6*u)+'Z"/>':'');
  }
  function drawCubes(){
    panel.classList.add("ifCubes");
    const pts=d.points.map(([a,b])=>[300+9*a,134-9*b]),face=regions[pick],
      includes=(a,b)=>face.some((v,j)=>v===a&&face[(j+1)%face.length]===b);
    $("ifModes").innerHTML=["面 3 染色","模 3 流"].map((s,i)=>pairButton("ifmode",i,s,step===i)).join("");
    const polygons=regions.slice(0,10).map((p,i)=>'<polygon data-ifpick="'+i+'" points="'+p.map(v=>pts[v]).join(" ")+
      '" fill="'+(step?"var(--tint)":fills[i%5+1])+'"/>').join("");
    const arcs=d.arcs.map(([a,b,f])=>edge(pts[a],pts[b],!f?"#a23751":!step&&(includes(a,b)||includes(b,a))?"#154f4c":step?hot:"#5b696c",
      !f||(!step&&(includes(a,b)||includes(b,a)))?5:2.3,7,!!step&&!!f,!f)).join("");
    const labels=regions.slice(0,10).map((p,i)=>{
      const [x,y]=p.reduce(([x,y],j)=>[x+pts[j][0]/p.length,y+pts[j][1]/p.length],[0,0]);
      return text(x,y,[2,3,2,3,1][i%5],"#193948",23);
    }).join("");
    $("ifPlot").innerHTML='<svg role="img" aria-label="两个立方体图与割边" viewBox="0 0 600 275">'+
      '<rect data-ifpick="10" width="600" height="275" rx="10" fill="'+(step?"var(--surface)":fills[0])+'"/>'+
      polygons+arcs+pts.map(p=>dot(p,6,step?"var(--ink)":"#263a45")).join("")+
      (step?text(300,115,"0","var(--warn)",23):labels+text(300,40,"1","#193948",23))+'</svg>';
    $("ifNav").innerHTML=step?"":pairButton("ifpick",(pick+10)%11,"上一个面")+'<span>'+(pick===10?"外部面":"第 "+(pick+1)+" 个面")+'</span>'+pairButton("ifpick",(pick+1)%11,"下一个面");
    $("ifKeys").innerHTML=step?"":pairButton("ifpick",1,"左侧五度面",pick===1)+pairButton("ifpick",10,"外部面",pick===10)+pairButton("ifpick",6,"右侧五度面",pick===6);
    $("ifReport").innerHTML=step?"<b>割边的流量为 0</b>，其余各弧的流量均为 1。各顶点的净流出量都能被 3 整除。":
      '<b>面度 '+face.length+'　颜色 '+(pick===10?1:[2,3,2,3,1][pick%5])+'</b>　'+(pick===10?"环绕两图的外部面边界两次经过割边。":"共有两个五度面、八个四度面和一个十二度面。");
    $("ifGuide").textContent="虚线表示割边。"+(step?"所有顶点的度都等于 3。":"数字表示面色。选择一个面，查看它的边界。");
  }
  function draw(){
    if(cubes){drawCubes();return;}
    const pet=step>=5,blend=step>=6,paint=step===4,pts=pet?Array.from({length:10},(_,j)=>{
      const a=j*2*Math.PI/5,r=j<5?168:86;return [190+r*Math.sin(a),187-r*Math.cos(a)];
    }):[[160,28],[26,260],[160,182],[294,260]];
    const arcs=(pet?d.pet:step?d.full:d.start).map(([a,b,f],i)=>!step&&flips.has(i)?[b,a,-f]:
      [a,b,blend?[d.binary[i],d.ternary[i],d.binary[i]+2*d.ternary[i],3*d.binary[i]+d.ternary[i]][step-6]:step===2?d.unit[i]:step===3?d.half[i]:paint?d.paint[i]:f]);
    $("ifModes").innerHTML=titles.map((s,i)=>pairButton("ifmode",i,s,i===step)).join("")+
      pairButton("ifmode",8,"边值的合成",blend);
    $("ifNav").innerHTML=blend?tags.slice(6).map((s,i)=>pairButton("ifmode",i+6,s,step===6+i)).join(""):pairButton("ifmode",(step+5)%6,"上一步")+'<span>'+(step+1)+' / 6</span>'+pairButton("ifmode",(step+1)%6,"下一步");
    let lines="",labels="";
    arcs.forEach(([a,b,z],i)=>{
      const p=pts[a],q=pts[b],bold=blend?pick===i:pet?a===pick||b===pick:paint?pick===i:step===1||step===3?Math.abs(z)%2:!!z,
        c=blend&&bold?"#b34162":paint?stroke[z]:z<0?"var(--warn)":bold?hot:"var(--minor)",
        x=(p[0]+q[0])/2,y=(p[1]+q[1])/2;
      lines+=edge(p,q,c,bold?paint?5:3.6:1.7,paint?0:17,!paint,z===0);
      if(!step||paint||blend)lines+='<path d="M'+p+'L'+q+'" stroke="transparent" stroke-width="18" data-ifpick="'+i+'"/>';
      labels+='<g'+(!step||paint||blend?' data-ifpick="'+i+'"':'')+'>'+dot([x,y],pet?10:13,paint?c:"var(--surface)")+
        text(x,y,fmt(z),paint?"white":c,pet?16:17)+'</g>';
    });
    const nodes=pts.map((p,i)=>{
      const active=pet&&!blend&&pick===i;
      return '<g'+(pet&&!blend?' data-ifpick="'+i+'"':'')+'>'+dot(p,16,active?hot:"var(--surface)","var(--ink)")+
        text(...p,vertex(i),active?"var(--surface)":"var(--ink)",pet?15:17)+'</g>';
    }).join("");
    $("ifPlot").innerHTML='<svg role="img" aria-label="'+tags[step]+'" viewBox="'+(pet?"0 0 380 350":"0 0 320 286")+'">'+lines+labels+nodes+'</svg>';
    const names=arcs.map(([a,b])=>vertex(a)+(paint?"":"→")+vertex(b)),
      balance=i=>[0,1].map(j=>arcs.reduce((s,e)=>e[j]===i?s+e[2]:s,0));
    let help="",keys="",info="";
    if(!step||paint){
      keys=names.map((n,j)=>pairButton("ifpick",j,n,paint?j===pick:flips.has(j))).join("");
      if(!step)keys+=pairButton("ifreset",0,"恢复原图");
    }else if(pet)keys=pts.map((_,j)=>pairButton("ifpick",j,vertex(j),j===pick)).join("");
    if(blend){
      const a=d.binary[pick],b=d.ternary[pick],z=arcs.map(e=>Math.abs(e[2])),
        row=(s,x,idx)=>'<tr'+(step===idx?' class="ifSelected"':'')+'><th>'+s+'</th><td>'+fmt(x)+'</td></tr>';
      keys=pairButton("ifpick",(pick+14)%15,"上一条弧")+'<span>'+(pick+1)+' / 15</span>'+pairButton("ifpick",(pick+1)%15,"下一条弧");
      info='<b>'+names[pick]+'</b><table><tbody>'+row("f",a,6)+row("g",b,7)+row("f + 2g",a+2*b,8)+row("3f + g",3*a+b,9)+'</tbody></table>'+
        '最小绝对值 '+Math.min(...z)+'　最大绝对值 '+Math.max(...z);
      help="图 6.24 的定向。点选一条弧，查看两个流在这条弧上的取值。负号表示流向与箭头方向相反。";
    }else if(paint){
      const c=d.paint[pick];
      info='<b>'+names[pick]+'　颜色 '+c+'</b><br>'+["两个偶子图共有","只在第二个偶子图中","只在第一个偶子图中"][c-1]+
        '<br>f = '+d.full[pick][2]+'　(f+f′)/2 = '+d.half[pick];
      help="选择一条边，核对它在两个偶子图中的归属。每个顶点处三种颜色各出现一次。";
    }else{
      const rows=pet?[pick]:[0,1,2,3];
      info='<table><thead><tr><th>顶点</th><th>流出量</th><th>流入量</th><th>净流出量</th></tr></thead><tbody>'+
        rows.map(i=>{const [a,b]=balance(i);return '<tr><th>'+vertex(i)+'</th><td>'+fmt(a)+'</td><td>'+fmt(b)+'</td><td>'+fmt(a-b)+'</td></tr>';}).join("")+'</tbody></table>';
      if(!step)info+=(arcs.every(e=>e[2]>0)?"正 4 流":"全非零 4 流")+"　负值弧数 "+arcs.filter(e=>e[2]<0).length;
      help=["点选一条弧，将它反向并将流量改为相反数。","加粗的弧上流量为奇数，构成第一个偶子图。",
        "在第一个偶子图中给各弧赋值 1 或 −1，其余弧赋值 0。","加粗的弧上流量为奇数，构成第二个偶子图。","",
        "点选一个顶点，查看关联弧的流量。每条弧上的流量都是 1 至 4 中的整数。"][step];
    }
    $("ifKeys").innerHTML=keys;
    $("ifReport").innerHTML='<strong>'+tags[step]+'</strong>'+info;
    $("ifGuide").textContent=help;
  }
  panel.onclick=e=>{
    const el=e.target.closest("[data-ifmode],[data-ifpick],[data-ifreset]");if(!el)return;
    const {ifmode,ifpick,ifreset}=el.dataset;
    if(ifmode!=null){if(!cubes&&(step<6||+ifmode<6))pick=0;step=+ifmode;}
    if(ifpick!=null){
      if(!cubes&&!step)flips.has(+ifpick)?flips.delete(+ifpick):flips.add(+ifpick);
      else pick=+ifpick;
    }
    if(ifreset!=null)flips.clear();
    const key=Object.keys(el.dataset)[0],parent=el.parentElement;
    draw();
    if(!e.detail)parent.querySelector('button[data-'+key+'="'+el.dataset[key]+'"]')?.focus({preventScroll:true});
  };
  draw();
}

const petActViews=new Map([["ex-7.2.1",0],["text-7.2-euler",0],["problem-7.2.2",0],["ex-7.1.2",0],["text-7.1-pairs",0],["text-7.1-line",0],
  ["ex-7.1.1",1],["text-7.1-ring",2],["def-7.1-p290-1",0],["def-7.1-p290-2",1]]);
function petActPanel(){
  return '<figure id="petActPanel" class="viz"><div id="paModes" class="vizBar"></div>'+
    '<div id="paNav" class="vizBar"></div><div id="paTable"></div><div id="paPlots"></div>'+
    '<div id="paInfo" aria-live="polite"></div><div id="paDots" class="vizBar"></div><figcaption id="paHelp"></figcaption></figure>';
}
function initPetAct(id){
  const d=db.petAct,panel=$("petActPanel"),seq=n=>Array.from({length:n},(_,i)=>i),
    names=["Petersen 图","无向圈","有向圈"],full=d.acts.slice().sort((a,b)=>a.p.join("").localeCompare(b.p.join(""))),
    same=(a,b)=>a.every((v,i)=>b[i]===v),
    pair=i=>"{"+d.pairs[i].slice().sort().map(n=>n+1).join(", ")+"}",
    perm=vs=>{let k=vs.slice(),order=1;while(!k.every((v,i)=>v===i)&&order<120){k=k.map(v=>vs[v]);order++}return order},
    button=(key,value,text,on)=>'<button data-pa="'+key+'" data-v="'+value+'"'+(on===undefined?'':' aria-pressed="'+on+'"')+'>'+text+'</button>';
  let mode=petActViews.get(id),n=7,idx=mode?1:24,pick=0,hold=-1;
  const count=()=>mode===0?full.length:n*(mode===2?1:2);
  const image=()=>mode===0?full[idx].image:d.rings[n-3][idx];
  function plot(at,isImage){
    const size=mode? n:10,unit=mode? n:5,radius=mode&&n<6?20:17,
      pts=seq(size).map(i=>{
        const a=i*2*Math.PI/unit-Math.PI/2,r=mode||i<5?116:55;
        return [148+r*Math.cos(a),140+r*Math.sin(a)];
      }),edges=mode?seq(n).map(i=>[i,(i+1)%n]):d.pairs.flatMap((a,i)=>d.pairs.flatMap((b,j)=>
        i<j&&!a.some(x=>b.includes(x))?[[i,j]]:[])),near=new Set(),tag=(isImage?"顶点的像":"原顶点")+"  "+(at+1)+(mode?"":"   "+pair(at));
    let out='<svg viewBox="0 0 296 314" role="group" aria-label="'+tag+'">';
    for(const [i,j] of edges){
      const hot=i===at||(mode!==2&&j===at),[x,y]=pts[i],[a,b]=pts[j],len=Math.hypot(a-x,b-y),u=(a-x)/len,v=(b-y)/len,
        ex=a-u*radius,ey=b-v*radius;
      if(hot)near.add(i===at?j:i);
      out+='<g class="'+(hot?"paHot":"paLine")+'"><path d="M'+x+' '+y+'L'+ex+' '+ey+'" stroke="currentColor" stroke-width="'+(hot?4.2:2.1)+'"/>';
      if(mode===2)out+='<path d="M'+ex+' '+ey+'l'+(-13*u+5*v)+' '+(-13*v-5*u)+'l'+(-10*v)+' '+(10*u)+'Z" fill="currentColor"/>';
      out+='</g>';
    }
    pts.forEach(([x,y],i)=>{
      const src=isImage?image().indexOf(i):i;
      out+='<g class="paSite '+(i===at?"paPick":near.has(i)?"paNear":"")+'" role="button" tabindex="0" aria-label="'+(isImage?"像":"原顶点")+' '+(i+1)+'" aria-pressed="'+(i===at)+'" data-pa="pick" data-v="'+src+'" transform="translate('+x+' '+y+')">'+
        '<title>'+(i+1)+(mode?'':'  '+pair(i))+'</title><circle r="'+radius+'"/><text y="6">'+(i+1)+'</text></g>';
    });
    return out+'<text x="148" y="305" class="paLegend">'+tag+'</text></svg>';
  }
  function draw(){
    const img=image(),fixed=img.filter((v,i)=>v===i).map(i=>i+1),cycle=mode!==0;
    $("paModes").innerHTML=names.map((s,i)=>button("mode",i,s,i===mode)).join("")+
      (cycle?'<label>阶 <select id="paOrder">'+seq(8).map(i=>'<option'+(i+3===n?' selected':'')+'>'+(i+3)+'</option>').join("")+'</select></label>':"");
    $("paNav").innerHTML=button("step",-1,"上一个")+'<span>第 '+(idx+1)+' 个，共 '+count()+' 个</span>'+button("step",1,"下一个")+
      button("unit",0,"恒等置换")+button("inverse",0,"逆置换");
    $("paTable").innerHTML=cycle?(mode===1?'<div class="vizBar">'+button("type",0,"旋转",idx<n)+button("type",1,"反射",idx>=n)+'</div>':"")+
      '<strong>i ↦ '+(idx%n)+(idx<n?" + ":" − ")+'i　(mod '+n+')</strong>':
      '<div class="paPerm"><span>i</span>'+seq(5).map(i=>'<span>'+(i+1)+'</span>').join("")+
      '<span>σ(i)</span>'+full[idx].p.map((v,i)=>button("swap",i,v+1,hold===i)).join("")+'</div>';
    $("paPlots").innerHTML=plot(pick,false)+plot(img[pick],true);
    $("paInfo").innerHTML='<strong>'+(pick+1)+' → '+(img[pick]+1)+'</strong>　置换的阶 '+perm(img)+'　不动点 '+fixed.length;
    $("paDots").innerHTML=img.map((v,i)=>button("pick",i,(i+1)+'→'+(v+1),pick===i)).join("");
    $("paHelp").textContent=cycle?"顶点从 1 开始编号，公式中的 i 从 0 开始计数。点选任一顶点，查看它的像。"+(mode===2?"粗线表示从所选顶点出发的弧。":""):
      "依次点选第二行的两个数，可交换它们的位置。点选原图中的顶点，可在另一幅图中查看它和各邻点的像。";
  }
  panel.addEventListener("change",e=>{
    if(e.target.id!=="paOrder")return;
    const rev=idx>=n,offset=idx%n;
    n=+e.target.value;idx=offset%n+(rev?n:0);
    pick%=n;draw();$("paOrder").focus({preventScroll:true});
  });
  function choose(el){
    const key=el.dataset.pa,value=+el.dataset.v,old=hold;
    hold=-1;
    if(key==="mode"){mode=value;pick=0;idx=mode?1:24}
    if(key==="step")idx=(idx+value+count())%count();
    if(key==="unit")idx=0;
    if(key==="type")idx=idx%n+value*n;
    if(key==="inverse"){
      const img=image(),inv=img.map((_,i)=>img.indexOf(i));
      pick=img[pick];idx=mode?d.rings[n-3].findIndex(t=>same(t,inv)):full.findIndex(t=>same(t.image,inv));
    }
    if(key==="pick")pick=value;
    if(key==="swap"){
      if(old<0)hold=value;
      else {const p=full[idx].p.slice();[p[old],p[value]]=[p[value],p[old]];idx=full.findIndex(t=>same(t.p,p))}
    }
    const group=el.closest("svg"),isImage=group&&group===group.parentNode.lastElementChild,
      parent=group?(isImage?"#paPlots svg:last-child":"#paPlots svg:first-child"):"#"+el.parentNode.closest("[id]").id;
    draw();
    panel.querySelector(parent+' [data-pa="'+key+'"][data-v="'+value+'"]')?.focus({preventScroll:true});
  }
  panel.addEventListener("click",e=>{const el=e.target.closest("[data-pa]");if(el)choose(el)});
  panel.addEventListener("keydown",e=>{if(e.target.matches("g.paSite")&&(e.key==="Enter"||e.key===" ")){e.preventDefault();choose(e.target)}});
  draw();
}

const cirStepsViews=new Map([
  ["def-7.2-p294-4",0],["def-7.2-p294-5",2],["ex-7.2.2",0],["text-7.2-first",4],
  ["text-7.2-figure75",0],["text-7.2-figure76",2],["text-7.2-abs",4],["text-7.2-rotate",1],
  ["thm-7.2.1",0],["text-7.2-figure77",0],["text-7.2-figure79",5],["text-7.2-gcd",7],
  ["problem-7.2.7",7],["problem-7.2.8",8],["text-7.2-extend",2],["text-7.2-three",8],
  ["problem-7.2.1",5]]);
function cirStepsPanel(){
  return '<figure class="viz" id="cirStepsPanel"><div id="csCases" class="vizBar"></div>'+
    '<div id="csOptions" class="vizBar"></div><div id="csJumps" class="vizBar"></div>'+
    '<div id="csLabel"></div><div id="csRings"></div><div id="csActions" class="vizBar"></div>'+
    '<div id="csStatus" aria-live="polite"></div><figcaption id="csHelp"></figcaption></figure>';
}
function initCirSteps(id){
  const data=db.cirSteps,host=$("cirStepsPanel"),seq=n=>Array.from({length:n},(_,i)=>i),
    gcd=(a,b)=>b?gcd(b,a%b):a,list=v=>"{"+v.join(", ")+"}",
    cases=["图 7.5(a)","图 7.5(b)","图 7.6(a)","图 7.6(b)","三点路与三角形","图 7.9 D","图 7.15","D(8, {2, 4})","传递竞赛图","图 7.9 H"],
    btn=(key,i,label,on)=>'<button data-cs="'+key+'" data-i="'+i+'" aria-pressed="'+on+'">'+label+'</button>';
  let kind,n,dir,steps,src,dst,del,printed;
  function preset(k){
    kind=k;
    const [order,...moves]=data.cases[k]||[3];
    n=order;steps=moves;dir=![2,3,4,6].includes(k);src=k===9?1:0;dst=k===8?1:k===9?2:(n>4?3:1);
    printed=k===4&&id!=="text-7.2-first";
    del=k===8||(["thm-7.2.1","text-7.2-extend"].includes(id)&&k===cirStepsViews.get(id));
  }
  function graph(){
    if(kind===8)return data.ordered;
    if(kind===9)return data.fork;
    const adj=(i,j)=>steps.some(k=>data.shifts[n-2][k][i]===j);
    return seq(n).flatMap(i=>seq(n).filter(j=>dir?adj(i,j):i<j&&
      (printed?steps.includes(j-i):adj(i,j)||adj(j,i))).map(j=>[i,j]));
  }
  function plot(side,edges,removed,selected,neigh,caption){
    const r=n>=10?15:19,sites=seq(n).map(i=>{
      const a=(i/n-.25)*2*Math.PI+(kind===9?-Math.PI/2:0);
      return [150+118*Math.cos(a),145+118*Math.sin(a)];
    });
    let s='<svg viewBox="0 0 300 315" role="group" aria-label="'+caption+'">';
    for(const [a,b] of edges){
      if(removed&&(a===selected||b===selected))continue;
      const hot=!removed&&(a===selected||(!dir&&b===selected)),
        [x,y]=sites[a],[ex,ey]=sites[b],len=Math.hypot(ex-x,ey-y),u=(ex-x)/len,v=(ey-y)/len,
        paired=dir&&edges.some(([i,j])=>a===j&&b===i),off=paired?5:0,
        xx=ex-r*u-off*v,yy=ey-r*v+off*u;
      s+='<g class="'+(hot?"csHot":"csLine")+'"><title>'+a+(dir?" → ":" − ")+b+'</title>'+
        '<path stroke="currentColor" stroke-width="'+(hot?4:2)+'" d="M'+(x-off*v)+' '+(y+off*u)+'L'+xx+' '+yy+'"/>';
      if(dir)s+='<path fill="currentColor" d="M'+xx+' '+yy+'l'+(-11*u+4.5*v)+' '+(-11*v-4.5*u)+'l'+(-9*v)+' '+(9*u)+'Z"/>';
      s+='</g>';
    }
    sites.forEach(([x,y],i)=>{
      const on=i===selected;
      s+='<g transform="translate('+x+' '+y+')" class="csSite '+(on?(removed?"csRemoved":"csSelected"):neigh.includes(i)&&!removed?"csNext":"")+'" tabindex="0" role="button" aria-label="'+(side?"右图":"左图")+' '+i+'" aria-pressed="'+on+'" data-cs="side'+side+'" data-i="'+i+'">'+
        '<circle r="'+r+'"/><text y="6">'+i+'</text></g>';
    });
    return s+'<text class="csCaption" x="150" y="304">'+caption+'</text></svg>';
  }
  function show(){
    const order=kind===8,fork=kind===9,special=order||fork,counter=kind===4,
      jumps=seq(dir?n-1:Math.floor(n/2)).map(i=>i+1),
      nodes=seq(n),edges=graph(),d=steps.reduce(gcd,n),delta=(n+dst-src)%n,
      out=i=>nodes.filter(j=>edges.some(([x,y])=>x===i&&y===j||(!dir&&x===j&&y===i))),
      shift=data.shifts[n-2][delta],others=i=>nodes.filter(j=>j!==i),
      image=order?nodes.map(i=>i===src?dst:others(dst)[others(src).indexOf(i)]):
        fork?[0,2,1]:shift,
      good=nodes.every(i=>out(i).every(j=>out(image[i]).includes(image[j]))),
      reach=nodes.filter(i=>(i-src)%d===0);
    $("csCases").innerHTML=cases.map((s,i)=>btn("case",i,s,i===kind)).join("");
    $("csOptions").innerHTML=special?"":'<label>阶 <select id="csN">'+seq(11).map(i=>
      '<option'+(i+2===n?' selected':'')+'>'+(i+2)+'</option>').join("")+'</select></label>'+
      btn("type",1,"有向",dir)+btn("type",0,"无向",!dir);
    $("csJumps").innerHTML=special?"":'<span>步长</span>'+jumps.map(i=>btn("step",i,i,steps.includes(i))).join("");
    $("csLabel").innerHTML=order?"三阶传递竞赛图":fork?"图 7.9 H":
      (printed?"|j−i| ∈ "+list(steps):(dir?"D(":"G(")+n+", "+(dir?"":"±")+list(steps)+")")+
      (printed?"":'　<span>最大公因数 <b>'+d+'</b> · '+(d>1?(dir?"非":"不"):"")+(dir?"强连通":"连通")+'</span>');
    $("csRings").innerHTML=[src,dst].map((p,i)=>plot(i,edges,del,p,out(p),
      del?"删去 "+p:(dir?"出度":"度")+" d"+(dir?"⁺":"")+"("+p+") = "+out(p).length)).join("");
    $("csActions").innerHTML=counter?btn("print",1,"按印刷公式",printed)+btn("print",0,"按正负步长",!printed):
      fork?"":btn("delete",0,"原图",!del)+btn("delete",1,"删去一个顶点",del);
    const pairs=nodes.filter(i=>!del||i!==src).map(i=>'<span>'+i+'→'+image[i]+'</span>').join("");
    $("csStatus").innerHTML='<div class="csMap">'+pairs+'</div>'+
      (order?(good?"恒等置换":del?"删点图同构，但此对应不能延拓为原图的自同构。":"两点出度不同，不能用点自同构将它们互换。"):
      fork?"交换顶点 1 和 2，两条弧可以互换。":printed?(good?"这个置换保持邻接关系。":"这个置换没有保持邻接关系。"):
      (del?"两幅删点图之间的这个同构可以延拓。":'π<sup>'+delta+'</sup>('+src+') = '+dst+'　可达的顶点 <b>'+list(reach)+'</b>'));
    $("csHelp").textContent=fork?"公共起点 0 保持不动。点选顶点可查看它的像。":
      (order?"点选两图中的顶点，按编号从小到大对应其余两点。":
      (kind===5?"只有对角线上的弧有反向弧。":"")+"点选左图和右图的顶点，可以改变起点及其像。点选步长可将它加入或移出集合。");
  }
  function click(b){
    const key=b.dataset.cs,i=+b.dataset.i;
    if(key==="case")preset(i);
    if(key==="step"||key==="type"){
      printed=false;kind=-1;
      if(key==="type"){dir=!!i;if(!dir)steps=steps.filter(x=>x<=n/2)}
      else steps=steps.includes(i)?steps.filter(x=>x!==i):[...steps,i].sort((x,y)=>x-y);
    }
    if(key==="print")printed=!!i;
    if(key==="delete")del=!!i;
    if(key==="side0")src=i;
    if(key==="side1")dst=i;
    if(kind===9){if(key==="side1")src=[0,2,1][dst];dst=[0,2,1][src]}
    show();
    host.querySelector('[data-cs="'+key+'"][data-i="'+i+'"]')?.focus({preventScroll:true});
  }
  host.onclick=e=>{const b=e.target.closest("[data-cs]");if(b)click(b)};
  host.onkeydown=e=>{if(e.target.matches("g[data-cs]")&&["Enter"," "].includes(e.key)){e.preventDefault();click(e.target)}};
  host.onchange=e=>{
    if(e.target.id!=="csN")return;
    n=+e.target.value;kind=-1;printed=false;src%=n;dst%=n;
    steps=steps.filter(k=>dir?k<n:2*k<=n);
    show();$("csN").focus({preventScroll:true});
  };
  preset(cirStepsViews.get(id));show();
}

const semiViews=new Map([
  ["text-7.2-figure711",0],["thm-7.2.3",1],["cor-7.2.3",2],["text-7.2-isolate",2],
  ["def-7.2-p298-2",3],["def-7.2-p298-3",3],["def-7.2-p298-4",4],
  ["text-7.2-folkman",3],["text-7.2-seeds",3],["text-7.2-twins",3],
  ["text-7.2-walks",4],["text-7.2-many",4],["text-7.2-least",4]]);
function semiPanel(){
  return '<figure class="viz" id="semiPanel"><div class="vizBar" id="seCases"></div>'+
    '<div id="seMeta"></div><div id="seChoices" class="vizBar"></div>'+
    '<div id="sePlot"></div><div id="seSteps" class="vizBar"></div>'+
    '<div id="seInfo" aria-live="polite"></div><figcaption id="seCap"></figcaption></figure>';
}
function initSemi(id){
  const host=$("semiPanel"),s=db.semi,range=n=>Array.from({length:n},(_,i)=>i),
    labels=["图 7.11(a)","图 7.11(b)","三角形与孤立点","Folkman 图","Gray 图"],
    button=(k,i,name,on)=>'<button data-se="'+k+'" data-i="'+i+'" aria-pressed="'+on+'">'+name+'</button>',
    tri=t=>"("+t.join(",")+")",letter=i=>"ABCDE"[i];
  let kind,source,step,adj,names,n;
  function reset(k){
    kind=k;source=k===2?3:0;step=k===4?4:1;
    if(k<3){
      const a=k===0?s.prism:k===2?s.isolate:[[0,1,1],[1,0,0],[1,0,0]];
      n=a.length;adj=a.map(row=>range(n).filter(i=>row[i]));names=range(n).map(String);
    }else{
      const a=k===3?s.folk:s.gray,m=a.length;
      n=2*m;adj=range(n).map(()=>[]);
      a.forEach((r,i)=>r.forEach((v,j)=>{if(v){adj[i].push(j+m);adj[j+m].push(i)}}));
      names=k===3?s.points.map(([i,b])=>letter(i)+(b?"₂":"₁")).concat(s.pairs.map(([a,b])=>letter(a)+letter(b))):
        s.triples.map(t=>"点 "+tri(t)).concat(s.triples.map(([i,b,c])=>{
          const v=["∗","∗","∗"];v[(i+1)%3]=b;v[(i+2)%3]=c;return "直线 "+tri(v);
        }));
    }
  }
  function show(){
    const gray=kind===4,folk=kind===3,order=range(n);
    let hit=[source];
    for(let i=0;i<step;i++)hit=Array.from(new Set(hit.flatMap(j=>adj[j]))).sort((a,b)=>a-b);
    const state=i=>(i===source?" seStart":"")+(hit.includes(i)?" seHit":""),
      attrs=i=>' data-se="node" data-i="'+i+'" role="button" tabindex="0" aria-pressed="'+(source===i)+
        '" aria-label="'+names[i]+'"><title>'+names[i]+'</title>',
      W=gray?400:folk?340:326,H=gray?400:folk?445:217;
    $("seCases").innerHTML=labels.map((t,i)=>button("case",i,t,kind===i)).join("");
    $("seMeta").textContent=["三角柱图","三点路","", "图 7.12(a)","图 7.12(b)"][kind]+
      "　顶点数 "+n+"　边数 "+adj.reduce((c,r)=>c+r.length,0)/2;
    $("seChoices").innerHTML='<button data-se="move" data-i="-1">上一个</button>'+
      '<label>起点 <select id="seSelect">'+names.map((t,i)=>'<option value="'+i+'" '+(i===source?"selected":"")+'>'+t+'</option>').join("")+
      '</select></label><button data-se="move" data-i="1">下一个</button>';
    const coords=gray?s.triples.map(([x,y,z])=>[108+130*x-38*y,292-130*z+38*y]):
      folk?order.map(i=>[i<10?55:285,29+43*(i%10)]):
      [[[42,25],[42,192],[124,108],[284,25],[284,192],[202,108]],[[60,108],[255,30],[255,186]],[[72,36],[32,181],[182,181],[282,108]]][kind];
    let svg='<svg class="'+(gray?"seGrid":folk?"seFolk":"seSmall")+'" viewBox="0 0 '+W+' '+H+'" role="group" aria-label="'+labels[kind]+'">';
    if(gray){
      const lines=order.slice(27).sort((a,b)=>Number(hit.includes(a))-Number(hit.includes(b))||Number(a===source)-Number(b===source));
      for(const i of lines){
        const r=adj[i],d='M'+coords[r[0]].join(" ")+'L'+coords[r[2]].join(" ");
        svg+='<g class="seRail'+state(i)+'"'+attrs(i)+'<path d="'+d+'" stroke="transparent" stroke-width="15"/>'+
          '<path class="seInk" d="'+d+'"/></g>';
      }
    }else{
      const edges=order.flatMap(i=>adj[i].filter(j=>j>i).map(j=>[i,j]));
      const hot=([i,j])=>+([i,j].includes(source)&&step===1);
      if(folk)for(let i=0;i<5;i++)svg+='<rect class="sePair" x="27" y="'+(6+i*86)+'" rx="17" width="56" height="86"/>';
      for(const [i,j] of edges.sort((a,b)=>hot(a)-hot(b))){
        const common=adj[i].some(v=>adj[j].includes(v));
        svg+='<path class="seLink'+(hot([i,j])?" seUse":"")+(kind===0&&common?" seTriangle":"")+'" d="M'+coords[i].join(" ")+'L'+coords[j].join(" ")+'"><title>'+
          names[i]+" − "+names[j]+(kind===0?(common?"　两端点有公共邻点":"　两端点没有公共邻点"):"")+'</title></path>';
      }
    }
    coords.forEach(([x,y],i)=>{
      svg+='<g class="seNode'+state(i)+'" transform="translate('+x+' '+y+')"'+attrs(i)+
        (gray?'<circle class="seTouch" r="14"/>':'')+'<circle class="seDot" r="'+(gray?7.8:folk?17:18)+'"/>'+
        (gray?"":'<text y="5">'+names[i]+'</text>')+'</g>';
    });
    $("sePlot").innerHTML=svg+"</svg>";
    $("seSteps").innerHTML=range(5).map(i=>button("steps",i,i?i+" 步":"起点",step===i)).join("");
    $("seInfo").innerHTML='<b>'+names[source]+'</b>　度 '+adj[source].length+'　恰走 '+step+' 步　可到达的顶点 <b id="seCount">'+hit.length+'</b>'+
      '<div id="seList">'+hit.map(i=>button("node",i,names[i],i===source)).join("")+'</div>';
    $("seCap").textContent=(gray?"点选格点或直线，查看恰走指定步数可以到达的顶点。∗ 表示可以变化的坐标。直线相交不表示对应顶点相邻。":
      folk?"左边是 K₅ 中各顶点的两个副本，右边是 K₅ 的十条边。同一顶点的两个副本有相同的邻集。":
      kind===0?"三角形中的边用粗线表示。连接两个三角形的三条边的两端没有公共邻点。":
      kind===1?"两个端点可以互换，中间顶点的度与它们不同。":"孤立点的度为 0，三角形的三条边可以彼此映到对方。")+
      " 允许沿原边返回。";
  }
  function act(b){
    const key=b.dataset.se,i=+b.dataset.i;
    if(key==="case")reset(i);
    if(key==="move")source=(source+i+n)%n;
    if(key==="node")source=i;
    if(key==="steps")step=i;
    show();
    host.querySelector('[data-se="'+key+'"][data-i="'+i+'"]')?.focus({preventScroll:true});
  }
  host.onclick=e=>{const b=e.target.closest("[data-se]");if(b)act(b)};
  host.onkeydown=e=>{if(e.target.matches("g[data-se]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}};
  host.onchange=e=>{if(e.target.id==="seSelect"){source=+e.target.value;show();$("seSelect").focus({preventScroll:true})}};
  reset(semiViews.get(id));show();
}

const atomViews=new Map([
  ["def-7.2-p298-5","01"],["def-7.2-p298-6","34"],["def-7.2-p298-7","01"],
  ["text-7.2-trimmed","0234"],["thm-7.2.5","0234"],["text-7.2-outside","0234"],
  ["text-7.2-figure713","34"],["text-7.2-mincut","34"],["problem-7.2.4","01"],
  ["text-7.2-atomtable","34"]]);
function atomPanel(){
  return '<figure class="viz" id="atomPanel"><div class="vizBar" id="atMode"></div>'+
    '<div id="atPlot"></div><div id="atSets"></div><div class="vizBar" id="atStep"></div>'+
    '<div class="vizBar" id="atPick"></div><div id="atVerdict" aria-live="polite"></div>'+
    '<figcaption id="atHint"></figcaption></figure>';
}
function initAtom(id){
  const host=$("atomPanel"),arcs=db.atom.arcs,points=[[32,106],[141,183],[141,29],[338,106],[216,106]],
    rows=db.atom.sets.slice().sort((a,b)=>a.set.length-b.set.length||a.set.join("").localeCompare(b.set.join(""))),
    key=l=>l.join(""),idx=s=>rows.findIndex(r=>key(r.set)===s),fmt=l=>l.length?"{"+l.join(", ")+"}":"∅",
    yes=t=>t?"是":"不是",btn=(k,v,label,on)=>'<button data-at="'+k+'" data-v="'+v+'"'+
      (on===undefined?"":' aria-pressed="'+on+'"')+'>'+label+'</button>';
  let rev=false,cur=idx(atomViews.get(id));
  function plot(f,n){
    function arrow(a,b){
      const [x,y]=points[a],[u,v]=points[b],deg=Math.atan2(v-y,u-x)*180/Math.PI,
        w=Math.hypot(u-x,v-y),o=arcs.some(([s,t])=>s===b&&t===a)?5:0,
        on=rev?!f.includes(a)&&f.includes(b):f.includes(a)&&!f.includes(b);
      return '<g class="atArc'+(on?' atUse':'')+'" transform="translate('+x+' '+y+') rotate('+deg+') translate(0 '+o+')">'+
        '<path d="M19 0 H'+(w-28)+'"/><path d="M'+(w-19)+' 0l-11 -5v10z"/></g>';
    }
    return '<svg viewBox="0 0 370 212" aria-label="习题 7.2.4">'+arcs.map(([a,b])=>arrow(a,b)).join("")+
      points.map(([x,y],i)=>{
        const inF=f.includes(i),dim=inF?f.length===1:f.length===4;
        return '<g class="atNode '+(inF?"atF":n.includes(i)?"atN":"atO")+
          '" role="button" aria-pressed="'+inF+'" aria-disabled="'+dim+'" data-at="node" data-v="'+i+
          '" tabindex="0" transform="translate('+x+' '+y+')"><circle r="22" class="atTouch"/><circle r="17"/>'+
          '<text y="6">'+i+'</text></g>';
      }).join("")+'</svg>';
  }
  function draw(){
    const f=rows[cur].set,n=rows[cur][rev?"in":"out"],r=points.map((_,i)=>i).filter(i=>!f.includes(i)&&!n.includes(i)),
      cut=n.length===1&&(n[0]===1||n[0]===2),part=cut&&r.length>0,sign=rev?"负":"正",
      role=rev?"内邻集":"外邻集",state=key(f);
    $("atMode").innerHTML=btn("dir",0,"按外邻集",!rev)+btn("dir",1,"按内邻集",rev);
    $("atPlot").innerHTML=plot(f,n);
    $("atSets").innerHTML=[["F",f,"atF"],[role,n,"atN"],["外部",r,"atO"]].map(([tag,l,cls])=>
      '<div class="'+cls+'"><span>'+tag+'</span><b>'+fmt(l)+'</b></div>').join("");
    $("atStep").innerHTML=btn("move",-1,"上一个")+'<span>第 '+(cur+1)+' 个，共 '+rows.length+' 个</span>'+btn("move",1,"下一个");
    $("atPick").innerHTML=[rev?"02":"01","34","0234"].map(s=>btn("pick",s,s==="0234"?"外部为空的反例":sign+"原子 "+fmt(rows[idx(s)].set),state===s)).join("");
    const note=!cut?"邻集不是最小分离集。":!r.length?
      (!rev&&state==="0234"?"按印刷定义，F 是正分片，却只含正原子 A 的一个顶点。":"若要求外部非空，这个点集就不是分片。"):
      state==="34"?"这个点集既是正原子又是负原子。":!rev&&state==="01"?
      "A={0,1} 与最小分离集 {1} 只有一个公共顶点。":"N⁻(F)={1}。";
    $("atVerdict").innerHTML='<div><span>按印刷定义</span><b>'+yes(cut)+sign+'分片</b></div>'+
      '<div><span>要求外部非空</span><b>'+yes(part)+sign+'分片</b></div><p>'+note+'</p>';
    $("atHint").textContent=(rev?"加粗的弧从内邻集指向 F。":"加粗的弧从 F 指向它的外邻集。")+
      "点选顶点可将它加入或移出 F，F 须保持为非空真子集。";
  }
  function act(el){
    const {at,v}=el.dataset;
    if(at==="dir")rev=!!(+v);
    if(at==="move")cur=(cur+rows.length+(+v))%rows.length;
    if(at==="pick")cur=idx(v);
    if(at==="node"){
      const f=rows[cur].set;
      const next=idx(key(points.map((_,i)=>i).filter(i=>f.includes(i)!==(i===+v))));
      if(next<0)return;
      cur=next;
    }
    const keep=document.activeElement===el;
    draw();
    if(keep)host.querySelector('[data-at="'+at+'"][data-v="'+v+'"]')?.focus({preventScroll:true});
  }
  host.onclick=e=>{const el=e.target.closest("[data-at]");if(el)act(el)};
  host.onkeydown=e=>{if(e.target.matches(".atNode")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}};
  draw();
}

const pairCutViews=new Map([
  ["text-7.2-figure715",0],["text-7.2-fourpairs",0],["cor-7.2.10.2",2],
  ["problem-7.2.6",2],["text-7.2-manyatoms",2],["thm-7.2.10",1],
  ["text-7.2-figure714",1],["eq-7.2.1",1],["eq-7.2.2",1]]);
function pairCutPanel(){
  return '<figure class="viz" id="pairCutPanel"><div id="pcModes" class="vizBar"></div>'+
    '<div id="pcChoices" class="vizBar"></div><div id="pcPlot"></div>'+
    '<div id="pcGroups"></div><div id="pcInfo" aria-live="polite"></div><figcaption id="pcHint"></figcaption></figure>';
}
function initPairCut(id){
  const {atoms,edges}=db.pairCut,host=$("pairCutPanel"),list=a=>"{"+a.join(", ")+"}",
    buttons=(k,options,on)=>options.map((s,i)=>'<button data-pc="'+k+'" data-n="'+i+'" aria-pressed="'+(i===on)+'">'+s+'</button>').join(""),
    xy=Array.from({length:8},(_,i)=>[161+129*Math.sin(i*Math.PI/4),159-129*Math.cos(i*Math.PI/4)]);
  let mode=pairCutViews.get(id),idx=0,pick=0;
  function draw(){
    const {pair,near}=atoms[idx],far=atoms[(idx+2)%4].pair,y=near[pick],
      incoming=i=>edges.filter(e=>e.includes(i)&&e.some(v=>pair.includes(v))).length,
      touch=(a,b)=>pair.includes(a)&&near.includes(b),names=["四个原子","按终点计数","删去最小分离集"];
    $("pcModes").innerHTML=buttons("mode",names,mode);
    $("pcChoices").innerHTML=buttons("pair",atoms.map(t=>list(t.pair)),idx);
    let plot='<svg role="group" viewBox="0 0 322 317" aria-label="图 7.15 · '+names[mode]+'">';
    for(let [a,b] of edges){
      if(mode===2&&(near.includes(a)||near.includes(b)))continue;
      if(touch(b,a))[a,b]=[b,a];
      const arrow=mode===1&&touch(a,b),hot=mode===1?arrow&&b===y:mode===2||pair.includes(a)&&pair.includes(b),
        [x1,y1]=xy[a],[x2,y2]=xy[b],d=Math.hypot(x2-x1,y2-y1),dx=(x2-x1)/d,dy=(y2-y1)/d,
        endX=x2-21*dx,endY=y2-21*dy;
      plot+='<g class="pcEdge '+(hot?"pcHot":arrow?"pcCross":"")+'"><title>'+a+(arrow?" → ":" − ")+b+'</title>'+
        '<path d="M'+x1+','+y1+'L'+endX+','+endY+'" stroke="currentColor" stroke-width="'+(hot?4:arrow?2:1.3)+'"/>';
      if(arrow)plot+='<path class="pcArrow" fill="currentColor" d="M'+endX+','+endY+'l'+(-11*dx+5*dy)+','+(-11*dy-5*dx)+'l'+(-10*dy)+','+(10*dx)+'Z"/>';
      plot+='</g>';
    }
    xy.forEach(([a,b],i)=>{
      const key=pair.includes(i)?"pcPart":near.includes(i)?"pcNear":"pcFar",
        isEnd=mode===1&&near.includes(i),value=isEnd?near.indexOf(i):atoms.findIndex(t=>t.pair.includes(i));
      plot+='<g class="pcNode '+key+(mode===2&&near.includes(i)?" pcRemoved":"")+'" data-pc="'+(isEnd?"end":"node")+
        '" data-n="'+i+'" data-value="'+value+'" transform="translate('+a+' '+b+')" role="button" tabindex="0" aria-label="顶点 '+i+
        '" aria-pressed="'+(isEnd?i===y:pair.includes(i))+'"><circle class="pcZone" r="25"/><circle r="19"/>'+
        '<text y="6">'+i+'</text>'+(isEnd&&i===y?'<circle r="23" class="pcRing"/>':"")+'</g>';
    });
    $("pcPlot").innerHTML=plot+'</svg>';
    $("pcGroups").innerHTML=[["原子 A",pair],["外邻集 T",near],["其余顶点",far]].map(([s,t])=>
      '<div><span>'+s+'</span><b>'+list(t)+'</b></div>').join("");
    $("pcInfo").innerHTML=mode===0?'<b>ν = 8　δ = λ = 5　κ = 4　a = 2</b><p>每个顶点的度均为 5。</p>':
      mode===2?'<b>κ = |T| = 4</b><p>删去 T 后剩下两个连通分支，各含两个顶点。</p>':
      '<div class="vizBar"><span>外邻集中的顶点</span>'+buttons("head",near,pick)+'</div>'+
      '<p>顶点 '+y+' 来自 A 的入弧数为 '+incoming(y)+'。</p><div>按起点计数　'+pair.length+' × (5 − 1) = 8</div>'+
      '<div>按终点计数　'+near.map(incoming).join(" + ")+' = 8</div>';
    $("pcHint").textContent=mode===1?"加粗的两条弧指向所选的终点。":"点选任一顶点，查看包含它的原子。";
  }
  function use(el){
    const k=el.dataset.pc,i=+el.dataset.n,val=+(el.dataset.value??i),keep=document.activeElement===el;
    if(k==="mode")mode=val;
    else if(k==="end"||k==="head")pick=val;
    else{idx=val;pick=0}
    draw();
    if(keep)host.querySelector(el.classList.contains("pcNode")?'.pcNode[data-n="'+i+'"]':'[data-pc="'+k+'"][data-n="'+i+'"]')?.focus({preventScroll:true});
  }
  host.onclick=e=>{const el=e.target.closest("[data-pc]");if(el)use(el)};
  host.onkeydown=e=>{if(e.target.matches(".pcNode")&&["Enter"," "].includes(e.key)){e.preventDefault();use(e.target)}};
  draw();
}

const cayViews=new Map([
  ...["def-7.3-p304-1","text-7.3-sets","ex-7.3.3","lem-7.3","text-7.3-figure716","thm-7.3.1",
    "def-7.3-p306-1","def-7.3-p306-2","text-7.3-word","def-7.3-p307-1","def-7.3-p307-2",
    "text-7.3-multiply","thm-7.3.2","thm-7.3.3","eq-7.3.1","eq-7.3.2","eq-7.3.3","eq-7.3.4",
    "text-7.3-iso","text-7.3-group","problem-7.3.2"].map(k=>[k,0]),
  ["text-7.3-turn",1],["problem-7.3.6",2]]);
function cayPanel(){
  return '<figure class="viz" id="cayPanel"><div id="cyModes" class="vizBar"></div><div id="cyLeft" class="vizBar"></div>'+
    '<div id="cyPair"></div><div id="cySteps" class="vizBar"></div><div id="cyInfo" aria-live="polite"></div>'+
    '<div id="cyGrid"></div><figcaption id="cyHint"></figcaption></figure>';
}
function initCay(id){
  const {mul,spin,pairs}=db.cay,host=$("cayPanel"),six=mul[0],g=i=>"g"+"₀₁₂₃₄₅"[i],
    buttons=(k,a,on)=>a.map((t,i)=>'<button data-cy="'+k+'" data-n="'+i+'" aria-pressed="'+(i===on)+'">'+t+'</button>').join(""),
    glyph=["(1)","(1 2)","(1 2 3)","(1 3 2)","(2 3)","(1 3)"],
    pos=[[156,124],[156,26],[204,205],[108,205],[25,256],[287,256]];
  let mode=cayViews.get(id),start=mode===1?1:2,left=mode===1?6:1,word=mode===1?[2]:[2,1],pick=0;
  function sixPlot(title,route){
    const end=route.at(-1);
    let svg='<svg role="group" viewBox="0 0 312 284" aria-label="'+title+'">';
    for(const a of six)for(const k of mode?[2]:[1,2]){
      const b=mul[a][k],[x,y]=pos[a],[u,v]=pos[b],d=Math.hypot(u-x,v-y),dx=(u-x)/d,dy=(v-y)/d,
        offset=k===1?7:0,cx=x-offset*dy,cy=y+offset*dx,ex=u-offset*dy-20*dx,ey=v+offset*dx-20*dy,
        hot=route.some((t,i)=>t===a&&route[i+1]===b),mid=(d/2-2),h=k===1?-15:-12;
      svg+='<g class="cyArc cyK'+k+(hot?" cyActive":"")+'"><title>'+g(a)+' · '+g(k)+' = '+g(b)+'</title>'+
        '<path stroke="currentColor" stroke-width="'+(hot?4:1.7)+'" d="M'+cx+','+cy+'L'+ex+','+ey+'"/>'+
        '<path fill="currentColor" d="M'+ex+','+ey+'l'+(-10*dx+4.8*dy)+','+(-10*dy-4.8*dx)+'l'+(-9.6*dy)+','+(9.6*dx)+'Z"/>'+
        '<text x="'+(x+mid*dx-h*dy)+'" y="'+(y+mid*dy+h*dx+5)+'">'+k+'</text></g>';
    }
    pos.forEach(([x,y],i)=>{
      const kind=i===end?" cyEnd":route.includes(i)?" cyVia":"";
      svg+='<g class="cyNode'+kind+'" data-cy="'+(title==="原图"?"node":"image")+'" data-n="'+i+'" tabindex="0" role="button" aria-label="'+
        g(i)+' = '+glyph[i]+'" transform="translate('+x+' '+y+')"><title>'+g(i)+' = '+glyph[i]+'</title><circle r="19"/><text y="6">'+g(i)+
        '</text>'+(i===route[0]?'<circle r="23" class="cyRing"/>':"")+'</g>';
    });
    return '<div><b>'+title+'</b>'+svg+'</svg><div class="cyTrace">'+route.map(g).join(" → ")+'</div></div>';
  }
  function eight(){
    const name=i=>pairs[i].join(""),delta=i=>[(pairs[i][0]-pairs[pick][0]+4)%4,(pairs[i][1]-pairs[pick][1]+2)%2].join(""),
      near=db.pairCut.edges.filter(t=>t.includes(pick)).map(t=>t.find(i=>i!==pick)).sort((a,b)=>a-b),
      xy=pairs.map((_,i)=>[148+121*Math.sin(i*Math.PI/4),148-121*Math.cos(i*Math.PI/4)]);
    $("cyPair").innerHTML=["循环图","对应的群元素"].map((title,k)=>{
      let s='<div><b>'+title+'</b><svg role="group" viewBox="0 0 296 296" aria-label="'+title+'">';
      for(const [x,y] of db.pairCut.edges){
        const hit=x===pick||y===pick;
        s+='<path stroke="'+(hit?"var(--accent)":"var(--border)")+'" stroke-width="'+(hit?3.2:1.6)+'" d="M'+xy[x]+'L'+xy[y]+'"/>';
      }
      xy.forEach(([x,y],i)=>{
        s+='<g role="button" tabindex="0" class="cyNode'+(i===pick?" cyEnd":near.includes(i)?" cyVia":"")+
          '" data-cy="pair" data-n="'+i+'" aria-label="'+i+' ↔ '+name(i)+'" transform="translate('+x+' '+y+')">'+
          '<circle r="20"/><text y="6">'+(k?name(i):i)+'</text></g>';
      });
      return s+'</svg></div>';
    }).join("");
    $("cyInfo").innerHTML='<b>'+pick+' ↔ '+name(pick)+'</b><table><tbody>'+
      [["邻点",String],["对应的群元素",name],["与所选顶点的差",delta]].map(([title,f])=>
        '<tr><th>'+title+'</th>'+near.map(i=>'<td>'+f(i)+'</td>').join("")+'</tr>').join("")+'</tbody></table>';
    $("cyHint").textContent="点选任一顶点，查看五个邻点与 S 中五个元素的对应。";
  }
  function draw(){
    if(mode===2){eight();return}
    const perm=left===6?spin:mul[left],route=[start];
    for(const k of word)route.push(mul[route.at(-1)][k]);
    $("cyModes").innerHTML='<b>图 7.16</b>'+buttons("mode",["S = {g₁, g₂}","T = {g₂}"],mode);
    $("cyLeft").innerHTML='<span>左乘</span>'+buttons("left",six.map(g).concat(mode?["只转动外圈"]:[]),left);
    $("cyPair").innerHTML=sixPlot("原图",route)+sixPlot("置换后",route.map(i=>perm[i]));
    $("cySteps").innerHTML=(mode?"":'<button data-cy="a">右乘 g₁</button>')+'<button data-cy="b">右乘 g₂</button>'+
      '<button data-cy="pop"'+(word.length?"":" disabled")+'>退一步</button><button data-cy="clear">从头开始</button>'+
      (mode?"":'<button data-cy="book">教材中的路</button>');
    $("cyInfo").innerHTML='<div>当前顶点　<b>'+g(route.at(-1))+' ↦ '+g(perm[route.at(-1)])+'</b></div>'+
      '<div>可达顶点　'+(mode?[start,mul[start][2],mul[start][3]]:six).map(g).join("、")+'</div>'+
      (left===6?"<div>外圈上的三个顶点依次移动一步，内圈不动。</div>":
        '<div>'+g(left)+' = '+glyph[left]+'　'+g(left)+' · '+g(start)+' = '+g(perm[start])+'</div>');
    $("cyGrid").innerHTML='<details'+($("cyGrid").querySelector("details[open]")?" open":"")+'><summary>置换乘法表</summary>'+
      '<table><thead><tr><th>·</th>'+six.map(i=>'<th>'+g(i)+'</th>').join("")+'</tr></thead><tbody>'+
      mul.map((row,i)=>'<tr><th>'+g(i)+'</th>'+row.map((v,j)=>'<td'+(i===left&&j===start?' class="cyProd"':"")+'>'+g(v)+'</td>').join("")+'</tr>').join("")+
      '</tbody></table>先施行列置换，再施行行置换。</details>';
    $("cyHint").textContent="点选顶点可改变起点。按右乘的次序逐步延长有向链，两图中相应的弧颜色相同。";
  }
  function use(el){
    const k=el.dataset.cy,i=+el.dataset.n,focus=document.activeElement===el,side=el.closest("#cyPair>div")?.previousElementSibling?1:0;
    if(k==="mode"){mode=i;left=i?6:1;start=i?1:2;word=i?[2]:[2,1]}
    if(k==="left")left=i;
    if(k==="pair")pick=i;
    if(k==="node"||k==="image"){start=k==="node"?i:(left===6?spin:mul[left]).indexOf(i);word=[]}
    if(k==="pop")word.pop();
    if(k==="clear")word=[];
    if(k==="book"){left=1;start=2;word=[2,1]}
    if(k==="a"||k==="b")word.push(k==="a"?1:2);
    draw();
    if(focus)host.querySelectorAll('[data-cy="'+k+'"]'+(Number.isInteger(i)?'[data-n="'+i+'"]':""))[k==="pair"?side:0]?.focus({preventScroll:true});
  }
  host.onclick=e=>{const b=e.target.closest("[data-cy]");if(b)use(b)};
  host.onkeydown=e=>{if(e.target.matches("g[data-cy]")&&[" ","Enter"].includes(e.key)){e.preventDefault();use(e.target)}};
  draw();
}

const frViews=new Map([
  ["def-7.3-p309-1",[0,1]],["text-7.3-figure717",[0,1]],["thm-7.3.4",[0,1]],
  ["text-7.3-levels",[0,1]],["text-7.3-length",[0,1]],["text-7.3-extension",[0,1]],
  ["text-7.3-reflection",[2,0]],["problem-7.3.3",[1,2]],["problem-7.3.4",[0,1]],
  ["text-7.3-perm4",[1,0]],["text-7.3-fourcut",[1,2]],["text-7.3-foursign",[1,3]],
  ["problem-7.3.7",[1,0]]]);
function frPanel(){
  return '<figure id="frPanel" class="viz"><div id="frExamples" class="vizBar"></div><div id="frModes" class="vizBar"></div>'+
    '<div id="frChoices" class="vizBar"></div><div id="frScroll"><div id="frPlot"></div></div>'+
    '<div id="frFocus"></div><div id="frRead" aria-live="polite"></div>'+
    '<figcaption id="frGuide"></figcaption><details id="frTable"><summary>置换表</summary><div></div></details></figure>';
}
function initFr(id){
  const host=$("frPanel"),{next,perms,lengths,reflect}=db.fr,
    positions=[[[380,302],[380,45],[501,503],[259,503],[47,626],[713,626]],[[159,36],[601,36],[141,141],[724,159],[206,206],[36,159],[310,249],[724,601],[619,141],[601,724],[36,601],[141,619],[450,249],[249,310],[554,206],[511,310],[159,724],[619,619],[206,554],[249,450],[310,511],[511,450],[554,554],[450,511]]],
    vectors=[[[0,0,21.45,18],[24.25,-14,24.25,-14],[0,0,28,0],[-24.25,-14,-24.25,-14],[0,0,-26.31,9.58],[0,28,0,28],[0,0,4.86,-27.57],[24.25,14,24.25,14],[0,0,-14,-24.25],[0,28,0,28],[0,0,-14,24.25],[-24.25,14,24.25,-14]],[[0,0,0,-14],[13.79,2.43,13.79,2.43],[-4.1,11.28,-2.43,13.79],[0,0,7,-12.12],[9.9,-9.9,9.9,-9.9],[3.62,13.52,3.62,13.52],[0,0,-13.52,3.62],[-2.43,-13.79,9,10.72],[12.69,-5.92,5.92,-12.69],[0,0,14,0],[-2.43,13.79,-2.43,13.79],[-11.28,-4.1,-13.79,-2.43],[0,0,-9.9,9.9],[-4.79,13.16,-7,12.12],[-3.62,13.52,-2.08,11.82],[0,0,-12.12,-7],[-9.9,-9.9,-9.9,-9.9],[13.52,-3.62,13.52,-3.62],[0,0,0,-14],[3.62,13.52,1.22,-13.95],[-2.43,-13.79,-3.62,-13.52],[0,0,12.12,7],[9.9,9.9,9.9,9.9],[-13.52,3.62,-13.52,3.62],[0,0,-3.62,-13.52],[13.79,-2.43,-10.72,9],[5.92,12.69,12.69,5.92],[0,0,7,-12.12],[-13.79,-2.43,-13.79,-2.43],[4.1,-11.28,2.43,-13.79],[0,0,-14,0],[2.43,-13.79,2.43,-13.79],[11.28,4.1,5.92,12.69],[0,0,3.62,13.52],[-13.79,2.43,10.72,-9],[-5.92,-12.69,-12.69,-5.92],[0,0,0,14],[4.79,13.16,2.08,11.82],[3.62,13.52,3.62,13.52],[0,0,14,0],[-10.39,6,-2.72,10.14],[13.79,2.43,13.52,-3.62],[0,0,-9.9,-9.9],[11.82,2.08,-13.95,-1.22],[-8.03,11.47,-11.82,-2.08],[0,0,14,0],[-13.52,3.62,3.59,-9.87],[13.79,-2.43,13.52,-3.62],[0,0,-7,12.12],[-9.9,9.9,-9.9,9.9],[-3.62,-13.52,-3.62,-13.52],[0,0,13.52,-3.62],[2.43,13.79,-9,-10.72],[-12.69,5.92,-5.92,12.69],[0,0,9.9,9.9],[13.16,4.79,12.12,7],[8.03,-11.47,11.82,2.08],[0,0,-14,0],[13.52,-3.62,-13.95,-1.22],[-13.79,2.43,-13.52,3.62],[0,0,0,-14],[6,10.39,10.14,2.72],[2.43,-13.79,-3.62,-13.52],[0,0,-14,0],[-13.16,4.79,-11.82,2.08],[-13.79,-2.43,-12.12,7],[0,0,9.9,-9.9],[-2.08,11.82,1.22,-13.95],[-11.47,-8.03,2.08,-11.82],[0,0,0,14],[-3.62,-13.52,9.87,3.59],[2.43,13.79,3.62,13.52]]],
    colors=["var(--accent)","var(--warn)","var(--keyword)"],
    options=(key,names,sel)=>names.map((s,i)=>'<button data-fr="'+key+'" data-n="'+i+'" aria-pressed="'+(i===sel)+'">'+s+'</button>').join(""),
    act=(key,label)=>'<button data-fr="'+key+'">'+label+'</button>',
    groupList=["图 7.17","四元对称群","单个生成元"],
    label=i=>type===1?String(i):"g"+"₀₁₂₃₄₅"[i],
    selected=()=>type===1?["a","b","ab"]:["1","2"],
    cycles=p=>{
      let s="",seen=new Set();
      p.forEach((v,i)=>{
        if(v===i||seen.has(i))return;
        let a=i,l=[];
        do{l.push(a+1);seen.add(a);a=p[a]}while(a!==i);
        s+="("+l.join(" ")+")";
      });
      return s||"e";
    },
    site=(xy,index,text,caption,cls,rad,fs,key="site")=>'<g class="frSite '+cls+'" transform="translate('+xy.join(" ")+
      ')" data-fr="'+key+'" data-n="'+index+'" role="button" tabindex="0" aria-label="'+caption+'"><title>'+caption+
      '</title><circle r="'+rad+'"/><text style="font-size:'+fs+'px" y="'+(fs*.34)+'">'+text+'</text></g>',
    path=(a,b,w)=>'<path d="M'+a+'L'+b+'" fill="none" stroke="currentColor" stroke-width="'+w+'"/>',
    dot=(p,r)=>'<circle cx="'+p[0]+'" cy="'+p[1]+'" r="'+r+'" fill="currentColor"/>',
    shifted=(p,vec,n=1)=>p.map((v,i)=>v+vec[i]*n);
  let [type,mode]=frViews.get(id),x=type?0:1,k=type?0:1,solo=false,zoom=1,mirror=0;
  function triangle(){
    const xy=reflect.map((_,i)=>{
      const a=(3*Math.floor(i/4)+Math.min(2,i%4)-.5)*2*Math.PI/9,r=i%4===3?178:121;
      return [207+r*Math.sin(a),207-r*Math.cos(a)];
    });
    let s='<svg viewBox="0 0 414 414" role="group" aria-label="一个生成元"><path d="M207,14V400" stroke="var(--minor)" stroke-width="1.6" stroke-dasharray="5 5"/>';
    xy.forEach((pt,i)=>{
      if(i%4===3)return;
      s+=path(pt,xy[(i+(i%4===2?2:1))%12],2.2);
      if(i%4===2)s+=path(pt,xy[i+1],2.2);
    });
    xy.forEach((pt,i)=>{
      s+=site(pt,i,i,i+" ↦ "+reflect[i],(i%4===0?"frOld ":"")+(i===mirror?"frChosen":i===reflect[mirror]?"frImage":""),19,16,"mirror");
    });
    $("frPlot").innerHTML=s+'</svg>';
    $("frModes").innerHTML="";
    $("frChoices").innerHTML='<span>顶点数　12</span><span>边数　12</span>';
    $("frFocus").innerHTML="";
    $("frRead").innerHTML='<b>反射　'+mirror+' ↦ '+reflect[mirror]+'</b><div>原顶点　0、4、8</div><div>原顶点的像　'+
      [0,4,8].map(i=>reflect[i]).join("、")+'</div>';
    $("frGuide").textContent="沿虚线反射后，原顶点与部分新增顶点互换。点选顶点，查看它在反射下的像。";
    $("frTable").hidden=true;
    $("frPlot").style.width="100%";
  }
  function replacement(a,b,k){
    const [l,r]=lengths[k],ends=[[34,121],[165,121],[336,121],[467,121]];
    let s='<svg viewBox="0 0 501 172" role="img" aria-label="'+label(a)+' → '+label(b)+'"><g color="'+colors[k]+'">';
    ends.slice(1).forEach((v,i)=>{s+=path(ends[i],v,3.3)});
    [l,r].forEach((n,i)=>{
      const p=ends[i+1],w=[i?18:-18,-19];
      for(let j=0;j<n;j++)s+=path(shifted(p,w,j),shifted(p,w,j+1),2.6)+dot(shifted(p,w,j+1),5.1);
      s+='<text x="'+(p[0]+(i?-31:31))+'" y="65" class="frMeasure">'+n+'</text>';
    });
    ends.forEach((p,i)=>{
      s+=dot(p,i===0||i===3?11:7)+'<text x="'+p[0]+'" y="157">'+[label(a),"u","u′",label(b)][i]+'</text>';
    });
    return s+'</g></svg>';
  }
  function expansion(a,b,k,ix,hot){
    const [x1,y1]=a,[x2,y2]=b,dx=x2-x1,dy=y2-y1,d=Math.hypot(dx,dy),
      r=k===0?(type?-11:-20):k===1?0:type?-18:-4,
      t=type?Math.min(.36,Math.max(.34,49/d)):Math.min(.39,Math.max(.29,49/d)),
      pos=z=>[x1+dx*z-dy*r/d,y1+dy*z+dx*r/d],pts=[pos(t),pos(1-t)],v=vectors[type][ix],
      rad=type?3.1:6,w=hot?(type?4:5):(type?1.65:2.8);
    let s=path(a,pts[0],w)+path(pts[0],pts[1],w)+path(pts[1],b,w);
    pts.forEach((p,i)=>{
      const step=v.slice(2*i,2*i+2);
      s+=dot(p,rad);
      for(let j=1;j<=lengths[k][i];j++)s+=path(shifted(p,step,j-1),shifted(p,step,j),w)+dot(shifted(p,step,j),rad);
    });
    return s;
  }
  function arrow(a,b,j,hot){
    const dx=b[0]-a[0],dy=b[1]-a[1],d=Math.hypot(dx,dy),u=dx/d,v=dy/d,
      r=j===0?(type?-8:-11):0,l=type?24:34,base=[a[0]-v*r,a[1]+u*r],tip=[b[0]-v*r-u*l,b[1]+u*r-v*l],
      m=type?15:21,h=m*.44;
    return path(base,tip,hot?(type?6:8):(type?3.1:4.3))+'<path fill="currentColor" d="M'+tip+'l'+(-m*u+h*v)+','+(-m*v-h*u)+
      'l'+(-2*h*v)+','+(2*h*u)+'Z"/>';
  }
  function draw(){
    $("frExamples").innerHTML=options("group",groupList,type);
    if(type===2){triangle();return}
    const xy=positions[type],labels=selected(),a=type===1?next:db.cay.mul.map(r=>r.slice(1,3)),N=a.length,M=a[0].length,
      groups=type?perms:db.cay.perms,y=a[x][k],A=[x,a[x][0]].sort((a,b)=>a-b),cut=mode>1,
      hit=(i,j)=>mode===2?A.includes(i)&&!A.includes(j):A.includes(j)&&!A.includes(i),
      near=[],blobs=[],expanded=mode===1,
      size=expanded?N*(2*M*M+M+1):N,edges=expanded?2*N*M*(M+1):N*M;
    $("frModes").innerHTML=options("mode",["Cayley 图","Frucht 图"].concat(type?["外邻集","内邻集"]:[]),mode);
    $("frChoices").innerHTML=(cut?act("other","换一个正原子"):
      '<span>弧的颜色</span>'+options("color",labels,k)+act("toggle",solo?"全部弧":"只看一种颜色"))+
      act("zoom",zoom===1?"放大":zoom===2?"缩小":"还原");
    a.forEach((row,i)=>row.forEach((j,c)=>{
      if(!cut&&solo&&c!==k)return;
      const hot=cut?hit(i,j):x===i&&c===k,p=xy[i],q=xy[j];
      if(cut&&hot)near.push(mode===2?j:i);
      blobs.push([hot,'<g class="frLink'+(hot?" frPrimary":"")+'" data-color="'+c+'" data-start="'+i+'" data-end="'+j+
        '" style="color:'+colors[c]+';opacity:'+(hot?1:cut?.14:.64)+'"><title>'+label(i)+' → '+label(j)+
        ' · '+labels[c]+'</title>'+(expanded?expansion(p,q,c,i*M+c,hot):arrow(p,q,c,hot))+'</g>']);
    }));
    const T=Array.from(new Set(near)).sort((a,b)=>a-b);
    let svg='<svg viewBox="0 0 760 '+(type?760:738)+'" role="group" aria-label="'+(expanded?"Frucht":"Cayley")+
      ' · '+groupList[type]+'">'+blobs.sort((a,b)=>a[0]-b[0]).map(d=>d[1]).join("");
    xy.forEach((p,i)=>{
      const mark=(cut?A.includes(i):i===x)?"frChosen":(cut?T.includes(i):i===y)?"frImage":"";
      svg+=site(p,i,label(i),label(i)+" = "+cycles(groups[i]),mark,type?21:31,type?22:30);
    });
    $("frPlot").style.width=(zoom*100)+"%";
    $("frPlot").innerHTML=svg+'</svg>';
    const counts='<div class="frCounts"><span>顶点数　'+size+'</span><span>'+(expanded?"边数":"弧数")+'　'+edges+'</span></div>';
    $("frFocus").innerHTML=cut?"":'<div class="vizBar">'+act("prev","前一条")+'<b>'+label(x)+' → '+label(y)+
      '　'+labels[k]+'</b>'+act("next","后一条")+'</div>'+(expanded?replacement(x,y,k):"");
    $("frRead").innerHTML=(cut?'<div>正原子　<b>{'+A.join(", ")+'}</b></div><div>'+(mode===2?"外邻集":"内邻集")+
      '　<b>{'+T.join(", ")+'}</b></div>':'<div>'+label(x)+' = '+cycles(groups[x])+'　'+label(y)+' = '+cycles(groups[y])+'</div>'+
      (expanded?'<p>从 u 和 u′ 分别接出长为 '+lengths[k][0]+' 和 '+lengths[k][1]+' 的路。</p>':""))+counts;
    $("frGuide").textContent=(cut?(mode===2?"加粗的弧从所选原子指向外邻集。":"加粗的弧从内邻集指向所选原子。"):
      "选择一个原顶点，再选择从它出发的一条弧。"+(expanded?"粗线标出替换这条弧时用到的边。":"")+(solo?"其余各边未画出。":""))+
      (type?"圆内为置换编号。按从右到左的顺序施行置换。":"");
    $("frTable").hidden=false;
    $("frTable").lastElementChild.innerHTML='<table><thead><tr><th>x</th><th>置换</th>'+labels.map(l=>'<th>'+l+'</th>').join("")+
      '</tr></thead><tbody>'+a.map((row,i)=>'<tr class="'+(i===x?"frCurrent":"")+'"><th>'+label(i)+'</th><td>'+cycles(groups[i])+
      '</td>'+row.map((t,c)=>'<td><button data-fr="cell" data-n="'+(i*M+c)+'" aria-pressed="'+
        (i===x&&c===k&&!cut)+'">'+label(t)+'</button></td>').join("")+'</tr>').join("")+'</tbody></table>';
  }
  function use(el){
    const name=el.dataset.fr,num=+el.dataset.n,focus=document.activeElement===el,M=type?3:2,N=type?24:6;
    if(name==="group"){type=num;mode=type===0?1:0;x=type?0:1;k=type?0:1;solo=false;zoom=1;mirror=0}
    if(name==="mode"){mode=num;solo=false}
    if(name==="color")k=num;
    if(name==="site")x=num;
    if(name==="mirror")mirror=num;
    if(name==="cell"){x=Math.floor(num/M);k=num%M;if(mode>1)mode=0}
    if(name==="toggle")solo=!solo;
    if(name==="other"){const first=Math.min(x,next[x][0]);x=next.findIndex((r,i)=>i>first&&i<r[0]);if(x<0)x=0}
    if(name==="prev"||name==="next"){
      const nextArc=(x*M+k+(name==="prev"?-1:1)+N*M)%(N*M);
      x=Math.floor(nextArc/M);k=nextArc%M;
    }
    if(name==="zoom")zoom=zoom===1?2:1;
    draw();
    if(zoom>1&&name!=="mirror"){
      const range=$("frScroll"),node=$("frPlot").querySelector(".frChosen").getBoundingClientRect(),box=range.getBoundingClientRect();
      range.scrollLeft+=node.left+node.width/2-box.left-box.width/2;
      range.scrollTop+=node.top+node.height/2-box.top-box.height/2;
    }
    if(focus)host.querySelector('[data-fr="'+name+'"]'+(Number.isInteger(num)?'[data-n="'+num+'"]':""))?.focus({preventScroll:true});
  }
  host.onclick=e=>{const el=e.target.closest("[data-fr]");if(el)use(el)};
  host.onkeydown=e=>{if(e.target.matches("g[data-fr]")&&[" ","Enter"].includes(e.key)){e.preventDefault();use(e.target)}};
  draw();
}

const involViews=new Map([["problem-7.3.8",0],["text-7.3-free",0],["text-7.3-watkins",1],
  ["text-7.3-odd",1],["text-7.3-blocks",1],["text-7.3-regular",0]]);
function involPanel(){
  return '<figure id="involPanel" class="viz"><div id="ivModes" class="vizBar"></div>'+
    '<div id="ivTypes" class="vizBar"></div><div id="ivNav" class="vizBar"></div>'+
    '<div id="ivPerm"></div><div id="ivPlots"></div><div id="ivRead" aria-live="polite"></div>'+
    '<div id="ivDots" class="vizBar"></div><figcaption id="ivHelp"></figcaption></figure>';
}
function initInvol(id){
  const panel=$("involPanel"),d=db.invol,pet=db.petAct,seq=n=>Array.from({length:n},(_,i)=>i),
    rows=pet.acts.filter(({p})=>p.every((j,i)=>p[j]===i)&&p.some((j,i)=>i!==j)).map(a=>({
      ...a,swaps:a.p.flatMap((j,i)=>i<j?["("+(i+1)+" "+(j+1)+")"]:[])
    })).sort((a,b)=>a.swaps.length-b.swaps.length||a.swaps.join("").localeCompare(b.swaps.join(""))),
    pair=i=>"{"+pet.pairs[i].slice().sort().map(x=>x+1).join(", ")+"}",
    point=(x,y,r,i,n)=>[x+r*Math.sin(2*Math.PI*i/n),y-r*Math.cos(2*Math.PI*i/n)],
    btn=(k,v,t,on)=>'<button data-iv="'+k+'" data-v="'+v+'"'+(on===undefined?"":' aria-pressed="'+on+'"')+'>'+t+'</button>',
    hit=(k,v,label,on)=>'role="button" tabindex="0" data-iv="'+k+'" data-v="'+v+'" aria-label="'+label+'" aria-pressed="'+on+'"',
    path=(a,b,c)=>'<path class="'+c+'" d="M'+a.join(" ")+' L'+b.join(" ")+'"/>',
    svg=(s,h=317)=>'<svg role="group" aria-label="'+s+'" viewBox="0 0 310 '+h+'"><text x="155" y="18">'+s+'</text>',
    tuple=i=>"("+Math.floor(i/6)+", "+i%6+")";
  const swapped=a=>pet.pairs.findIndex(([i,j])=>a.p[i]===j&&a.p[j]===i);
  let mode=involViews.get(id),type=0,index=0,pick=swapped(rows[0]),edge=0;
  const choices=()=>rows.filter(r=>!type||r.swaps.length===type);
  function petPlot(a,after){
    const pts=seq(10).map(i=>point(155,175,i<5?120:59,i,5));
    let s=svg(after?"置换后":"原图");
    pet.pairs.forEach((vs,i)=>pet.pairs.forEach((ws,j)=>{
      if(i<j&&!vs.some(x=>ws.includes(x)))s+=path(pts[i],pts[j],i===pick||j===pick?"ivHot":"ivLine");
    }));
    pts.forEach(([x,y],i)=>{
      const v=after?a.image[i]:i,fixed=a.image[i]===i;
      s+='<g transform="translate('+x+' '+y+')" class="ivNode'+(pick===i?" ivPick":"")+(fixed?" ivFixed":"")+'" '+
        hit(after?"img":"node",i,pair(v),pick===i)+'><title>'+pair(v)+'</title>'+
        (fixed?'<circle r="24" class="ivRim"/>':'')+'<circle r="19"/><text y="5">'+
        pet.pairs[v].slice().sort().map(x=>x+1).join(",")+'</text></g>';
    });
    return s+"</svg>";
  }
  function blocks(right){
    let s=svg(right?"线图的顶点":"原图的边",420);
    for(let b=0;b<2;b++){
      const y=127+197*b,active=Math.floor(edge/6)===b,
        pts=right?seq(6).map(i=>point(155,y,79,i,6)):[...seq(3).map(i=>point(155,y+18,105,i,3)),[155,y+18]],
        ne=d.steps.map(t=>(edge+t[1])%6);
      if(right){
        seq(6).forEach(i=>seq(6).forEach(j=>{
          if(i<j&&d.steps.some(t=>t[1]===j-i))
            s+=path(pts[i],pts[j],active&&(edge%6===i||edge%6===j)?"ivHot":"ivLine");
        }));
        pts.forEach(([x,z],i)=>{
          const k=6*b+i;
          s+='<g transform="translate('+x+' '+z+')" class="ivNode '+(k===edge?"ivPick":active?(ne.includes(i)?"ivNext":"ivOpp"):"")+'" '+
            hit("link",k,tuple(k),edge===k)+'><circle r="16"/><text y="5">'+i+'</text></g>';
        });
      }else{
        d.edges.forEach(([u,v],i)=>{
          const k=6*b+i,a=pts[u],c=pts[v],mid=a.map((x,j)=>(x+c[j])/2),opp=active&&!ne.includes(i)&&k!==edge;
          s+='<g class="ivLink '+(k===edge?"ivPick":opp?"ivOpp":"")+'" '+hit("edge",k,tuple(k),edge===k)+'>'+
            path(a,c,k===edge?"ivHot":opp?"ivDash":"ivLine")+path(a,c,"ivTarget")+
            '<circle cx="'+mid[0]+'" cy="'+mid[1]+'" r="14"/><text x="'+mid[0]+'" y="'+(mid[1]+5)+'">'+i+'</text></g>';
        });
        for(const [x,z] of pts)s+='<circle class="ivSite" cx="'+x+'" cy="'+z+'" r="5"/>';
      }
      s+='<text class="ivSide" x="17" y="'+(y+6)+'">'+b+'</text>';
    }
    return s+"</svg>";
  }
  function draw(){
    $("ivModes").innerHTML=["Petersen 图","两个 K₄"].map((t,i)=>btn("mode",i,t,mode===i)).join("");
    $("ivTypes").hidden=!!mode;$("ivPerm").hidden=!!mode;
    if(!mode){
      const all=choices(),a=all[index],fix=seq(10).filter(i=>i===a.image[i]);
      $("ivTypes").innerHTML=["全部","一个对换","两个不交对换"].map((t,i)=>btn("kind",i,t,type===i)).join("");
      $("ivNav").innerHTML=btn("move",-1,"上一个")+'<span>第 '+(index+1)+' 个，共 '+all.length+' 个</span>'+btn("move",1,"下一个");
      $("ivPerm").textContent="σ = "+a.swaps.join(" ");
      $("ivPlots").innerHTML=petPlot(a,false)+petPlot(a,true);
      $("ivRead").innerHTML='<strong>'+pair(pick)+' ↦ '+pair(a.image[pick])+'</strong><br>'+
        (a.image[pick]===pick?(pet.pairs[pick].every(x=>a.p[x]===x)?"该无序对的两个元素都不动。":"该无序对的两个元素互换。"):"")+
        '不动点 '+fix.length;
      $("ivDots").innerHTML=fix.map(i=>btn("fix",i,pair(i),i===pick)).join("");
      $("ivHelp").textContent="点选一个顶点，查看相应无序对在置换下的像。双圈标出不动点。";
    }else{
      $("ivNav").innerHTML="所在分支 "+[0,1].map(i=>btn("block",i,i,Math.floor(edge/6)===i)).join("");
      $("ivPlots").innerHTML=blocks(false)+blocks(true);
      $("ivRead").innerHTML='<strong>'+tuple(edge)+'</strong>　对边 '+tuple(Math.floor(edge/6)*6+(edge+3)%6)+
        '<br>相邻的四条边';
      $("ivDots").innerHTML=d.steps.map(([b,j])=>Math.floor(edge/6)*6+(edge+j)%6).map(i=>btn("next",i,tuple(i))).join("");
      $("ivHelp").textContent="点选原图中的边或线图中的点，查看它们的对应关系。虚线表示所选边的对边。";
    }
  }
  function choose(el){
    const key=el.dataset.iv,v=+el.dataset.v;
    if(key==="mode")mode=v;
    if(key==="kind"){type=v;index=0}
    if(key==="move")index=(index+v+choices().length)%choices().length;
    if(key==="kind"||key==="move")pick=swapped(choices()[index]);
    if(["fix","node","img"].includes(key))pick=v;
    if(["link","edge","next"].includes(key))edge=v;
    if(key==="block")edge=v*6+edge%6;
    draw();
    const target=panel.querySelector('[data-iv="'+key+'"][data-v="'+v+'"]')||panel.querySelector('[data-iv="link"][data-v="'+edge+'"]');
    target?.focus({preventScroll:true});
  }
  panel.addEventListener("click",e=>{const el=e.target.closest("[data-iv]");if(el)choose(el)});
  panel.addEventListener("keydown",e=>{if(e.target.matches("g[data-iv]")&&["Enter"," "].includes(e.key)){e.preventDefault();choose(e.target)}});
  draw();
}

const vt6Views=new Map(["minimum","empty","six","sixrows","sixboard"].map(k=>["text-7.3-"+k,k==="empty"?0:549]));
function vt6Panel(){
  return '<figure id="vt6Panel" class="viz"><div id="v6Sets" class="vizBar"></div>'+
    '<div id="v6Nav" class="vizBar"></div><div id="v6Samples" class="vizBar"></div>'+
    '<div id="v6Board"><div id="v6Graph"></div><div id="v6Table"></div></div>'+
    '<div id="v6Stats"></div><div id="v6Note" aria-live="polite"></div>'+
    '<div id="v6Laws" class="vizBar"></div><div id="v6Label"></div><figcaption id="v6Help"></figcaption></figure>';
}
function initVt6(id){
  const panel=$("vt6Panel"),data=db.vt6,points=[0,1,2,3,4,5],names=["A₀","A₁","A₂","B₀","B₁","B₂"],
    title=["全部邻接表","点可迁","出度与入度分别相等","闭链数不同"],
    deg=([a,b])=>a[0]===b[0]&&a[1]===b[1],ok=t=>deg(t)&&t[0][2]===t[1][2],
    nums=data.map((_,i)=>i),sets=[nums,nums.filter(i=>ok(data[i])),nums.filter(i=>deg(data[i])),
      nums.filter(i=>deg(data[i])&&!ok(data[i]))],
    bit=(x,y)=>(x<3?y<3?-1:2:y<3?5:7)+(y-x+6)%3,
    coord=i=>"("+Number(i>=3)+","+i%3+")",
    button=(k,v,label,on)=>'<button data-vt="'+k+'" data-v="'+v+'"'+(on===undefined?"":' aria-pressed="'+on+'"')+'>'+label+'</button>';
  let n=vt6Views.get(id),filter=0,pick=0,law=-1;
  const arc=(x,y)=>x!==y&&!!(n&(1<<bit(x,y)));
  function graph(){
    const pts=[[41,93],[145,33],[249,93],[41,197],[145,257],[249,197]];
    let s='<svg viewBox="0 0 290 290" role="group" aria-label="点选一个顶点，查看它的出弧。"><defs>';
    for(const a of ["Base","Active"])s+='<marker id="v6'+a+'" orient="auto" refX="9" refY="5" markerUnits="userSpaceOnUse" markerWidth="10" markerHeight="10" viewBox="0 0 10 10"><path d="M0 0L10 5L0 10Z"/></marker>';
    s+='</defs>';
    for(const x of [...points.filter(i=>i!==pick),pick])for(const y of points){
      if(!arc(x,y))continue;
      const [a,b]=pts[x],[c,d]=pts[y],r=Math.hypot(c-a,d-b),u=(c-a)/r,v=(d-b)/r,
        w=arc(y,x)?6:0,l=Math.sqrt(21*21-w*w),mode=x===pick?"Active":"Base";
      s+='<line class="v6'+mode+'" x1="'+(a+u*l-v*w)+'" y1="'+(b+v*l+u*w)+'" x2="'+(c-u*l-v*w)+'" y2="'+(d-v*l+u*w)+'" marker-end="url(#v6'+mode+')"/>';
    }
    pts.forEach(([x,y],i)=>{
      s+='<g transform="translate('+x+' '+y+')" role="button" tabindex="0" data-vt="pick" data-v="'+i+
        '" aria-pressed="'+(pick===i)+'" aria-label="'+names[i]+'" class="'+(pick===i?"v6Pick":arc(pick,i)?"v6Out":"")+
        '"><circle r="19"/><text y="6">'+names[i]+'</text></g>';
    });
    return s+'</svg><div>点选一个顶点，查看它的出弧。</div>';
  }
  function matrix(){
    let s='<div class="v6Matrix" role="group" aria-label="邻接矩阵"><span>↘</span>'+names.map(v=>'<b>'+v+'</b>').join("");
    for(const x of points){
      s+='<b class="'+(pick===x?"v6Row":"")+'">'+names[x]+'</b>';
      for(const y of points){
        const a=arc(x,y);
        s+=x===y?'<span>0</span>':'<button data-vt="cell" data-v="'+(x*6+y)+'" data-bit="'+bit(x,y)+
          '" aria-pressed="'+a+'" aria-label="'+names[x]+' → '+names[y]+'">'+Number(a)+'</button>';
      }
    }
    return s+'</div><div>点选一个非对角元，可同时改变三条弧。</div>';
  }
  function draw(){
    const t=data[n],set=sets[filter],index=set.indexOf(n),valid=ok(t);
    $("v6Sets").innerHTML=sets.map((z,i)=>button("filter",i,title[i]+" "+z.length,i===filter)).join("");
    $("v6Nav").innerHTML=button("move",-1,"上一张")+"第 "+(index+1)+" 张，共 "+set.length+" 张"+button("move",1,"下一张")+
      '<label>表号 <input id="v6Number" type="number" min="0" max="1023" value="'+n+'"></label>';
    $("v6Samples").innerHTML=button("sample",549,"两个有向三角形",n===549)+button("sample",581,"闭链数不同",n===581)+button("sample",0,"无边图",!n);
    $("v6Graph").innerHTML=graph();
    $("v6Table").innerHTML=matrix();
    $("v6Stats").innerHTML='<table><thead><tr><th>起点</th><th>出度</th><th>入度</th><th>长为 3 的有向闭链数</th></tr></thead><tbody>'+
      [0,1].map(i=>'<tr><th>'+names.slice(3*i,3*i+3).join(" ")+'</th>'+t[i].map((x,j)=>'<td class="'+(t[0][j]===t[1][j]?"":"v6Diff")+'">'+x+'</td>').join("")+'</tr>').join("")+'</tbody></table>';
    $("v6Note").textContent=!n?"全零表的 S 为空，不符合第 304 页的定义。":valid?
      "所有顶点的计数相同，在这组表中足以推出该图点可迁。":deg(t)?"各点的出度与入度分别相等，但长为 3 的有向闭链数不同。":"两组的计数不同，图不是点可迁的。";
    const laws=[0,1].flatMap(j=>t[j+2].map(k=>3*j+k));
    if(!laws.includes(law))law=laws[0]??-1;
    $("v6Laws").innerHTML=laws.map(v=>button("law",v,(v<3?"ℤ₂ × ℤ₃":"S₃")+"　k = "+v%3,v===law)).join("");
    let detail="";
    if(valid){
      const s=law>=3,k=law%3,skew=i=>i<3?i:3+(i+k)%3,
        S=points.filter(i=>arc(0,skew(i))).map(coord);
      detail='<div>(b,i) · (c,j) = (b+c, '+(s?"i+(−1)ᵇj":"i+j")+')</div>'+
        '<div>第一坐标模 2，第二坐标模 3。第二组平移 '+k+' 位。</div>'+
        '<div class="v6Keys">'+points.map(i=>button("pick",skew(i),coord(i)+" ↦ "+names[skew(i)],pick===skew(i))).join("")+'</div>'+
        '<strong>S = '+(S.length?"{"+S.join(", ")+"}":"∅")+'</strong>';
    }
    $("v6Label").innerHTML=detail;
    $("v6Help").textContent="表号从 0 开始。按 A₀、B₀ 到其余五点的邻接关系依次取十个二进制位，从低位到高位排列。";
  }
  function select(v){
    n=v;
    if(!sets[filter].includes(n))filter=0;
  }
  function action(el){
    const key=el.dataset.vt,v=+el.dataset.v;
    if(key==="filter"){filter=v;if(!sets[v].includes(n))n=sets[v][0]}
    if(key==="move"){const a=sets[filter];n=a[(a.indexOf(n)+v+a.length)%a.length]}
    if(key==="pick")pick=v;
    if(key==="sample")select(v);
    if(key==="cell"){pick=Math.floor(v/6);select(n^(1<<bit(pick,v%6)))}
    if(key==="law")law=v;
    draw();
    panel.querySelector('[data-vt="'+key+'"][data-v="'+v+'"]')?.focus({preventScroll:true});
  }
  panel.addEventListener("click",e=>{const el=e.target.closest("[data-vt]");if(el)action(el)});
  panel.addEventListener("change",e=>{
    if(e.target.id!=="v6Number")return;
    if(e.target.validity.valid&&e.target.value!=="")select(e.target.valueAsNumber);
    draw();
  });
  panel.addEventListener("keydown",e=>{
    if(e.target.matches("g[data-vt]")&&["Enter"," "].includes(e.key)){e.preventDefault();action(e.target)}
    if(e.target.id==="v6Number"&&e.key==="Enter")e.target.blur();
  });
  draw();
}

const boxDemoViews=new Map([
  ...["thm-7.4.1","text-7.4-figure718","problem-7.4.1"].map(k=>[k,0]),
  ...["text-7.4-torus","text-7.4-successors"].map(k=>[k,1]),
  ...["problem-7.4.2","text-7.4-even","text-7.4-flip"].map(k=>[k,2])]);
function boxDemoPanel(){
  return '<figure class="viz" id="boxDemoPanel"><div class="vizBar" id="bdTabs"></div>'+
    '<div class="vizBar" id="bdChoices"></div><div class="vizBar" id="bdStep"></div>'+
    '<div id="bdResult" aria-live="polite"></div><div id="bdGraph"></div>'+
    '<div id="bdOrder"></div><figcaption id="bdHelp"></figcaption></figure>';
}
function initBoxDemo(id){
  const root=$("boxDemoPanel"),data=db.boxDemo,range=n=>Array.from({length:n},(_,i)=>i),
    sub=n=>String(n).replace(/\d/g,j=>"₀₁₂₃₄₅₆₇₈₉"[j]),
    button=(k,v,t,active,off=false)=>'<button data-bd="'+k+'" data-v="'+v+'"'+
      (active===null?"":' aria-pressed="'+active+'"')+(off?" disabled":"")+'>'+t+'</button>',
    menu=(k,label,a,b,v,step=1)=>'<label>'+label+' <select id="bd'+k+'">'+
      range(1+(b-a)/step).map(i=>'<option'+(a+i*step===v?" selected":"")+'>'+(a+i*step)+'</option>').join("")+'</select></label>',
    pair=([x,y])=>"(x"+sub(x+1)+",y"+sub(y+1)+")",
    line=(p,q,c)=>'<line x1="'+p[0]+'" y1="'+p[1]+'" x2="'+q[0]+'" y2="'+q[1]+'" class="'+c+'"/>',
    svg=(w,h,title)=>'<svg viewBox="0 0 '+w+' '+h+'" role="group" aria-label="'+title+'" style="max-width:'+w+'px">',
    label=(p,t,c="")=>'<text x="'+p[0]+'" y="'+(p[1]+.5)+'" class="'+c+'">'+t+'</text>';
  let mode=boxDemoViews.get(id),n=5,m=3,before=false,bits=19,d=4,l=10,start=0,pos=0;
  function rings(){
    $("bdChoices").innerHTML=menu("N","圈长 n",3,8,n)+menu("M","层数 m",1,6,m);
    $("bdStep").innerHTML=button("layer",-1,"上一层",null,m===1)+button("phase",1,"拼接前",before,m===1)+
      button("phase",0,"拼接后",!before,m===1)+button("layer",1,"下一层",null,m===6);
    const walk=r=>data.grids[n-3][r-1].map(([x,y])=>[r%2?x:(n-x)%n,y]),
      tour=walk(m),base=m>1?walk(m-1):[],ring=range(n).map(i=>[i,m-1]),
      links=p=>p.map((x,i)=>[x,p[(i+1)%p.length]]),
      code=([x,y])=>x+y*n,order=([x,y])=>idx.get(code([x,y])),
      idx=new Map(tour.map((a,i)=>[code(a),i+1])),
      key=([a,b])=>Math.min(code(a),code(b))*100+Math.max(code(a),code(b)),
      old=[...links(base),...links(ring)],all=links(tour),
      prior=new Set(old.map(key)),now=new Set(all.map(key)),added=all.filter(e=>!prior.has(key(e))),
      removed=old.filter(e=>!now.has(key(e))),tags=new Map(),
      radius=54+(m-1)*31,mid=radius+21,
      pt=([i,j])=>{const a=2*Math.PI*(i-.5)/n;return [mid+(54+31*j)*Math.sin(a),mid-(54+31*j)*Math.cos(a)]};
    if(m>1){
      const x=removed[0][0],y=removed[0][1];
      [x,y,[x[0],m-1],[y[0],m-1]].forEach((a,i)=>tags.set(code(a),["x","y","u","v"][i]));
    }
    let s=svg(2*mid,2*mid,"图 7.18　C"+sub(n)+" □ P"+sub(m));
    for(const [a,b] of old)s+=line(pt(a),pt(b),now.has(key([a,b]))?"bdKept":before?"bdCut":"bdGhost");
    for(const [a,b] of added)s+=line(pt(a),pt(b),before?"bdPreview":"bdJoin");
    for(const a of tour){
      const p=pt(a),tag=tags.get(code(a));
      s+='<g class="'+(tag?"bdTag":"bdNode")+'"><title>'+pair(a)+'</title><circle cx="'+p[0]+'" cy="'+p[1]+'" r="11.6"/>'+
        label(p,tag||order(a))+'</g>';
    }
    $("bdGraph").innerHTML=s+"</svg>";
    $("bdResult").textContent="C"+sub(n)+" □ P"+sub(m)+"　"+(before?"两个圈，长分别为 "+n*(m-1)+" 和 "+n:"Hamilton 圈，长为 "+n*m);
    const names=p=>[...p,p[0]].map(a=>'<span'+(tags.has(code(a))?' class="bdSpot"':'')+'>'+ (tags.get(code(a))||order(a))+'</span>').join(" → ");
    $("bdOrder").innerHTML=(m>1?'<div class="bdKeys">'+Array.from(tags,([i,t])=>'<span>'+t+" = "+pair([i%n,Math.floor(i/n)])+'</span>').join("　")+'</div>':"")+
      (before?names(base)+"<br>"+names(ring):names(tour));
    $("bdHelp").textContent=m===1?"只有一层，沿原圈走一周。":before?"先选出两条边 xy 和 uv。虚线表示准备补入的边。":"删去两条虚线边 xy 和 uv，补入两条加粗的边 xu 和 yv。";
  }
  function tori(){
    const p=data.tori[bits],count=range(6).map(i=>p.filter(a=>a===i).length),coord=i=>"("+Math.floor(i/3)+","+i%3+")";
    $("bdChoices").innerHTML=button("mask",63,"全改第一坐标",bits===63)+button("mask",0,"全改第二坐标",bits===0);
    $("bdStep").innerHTML=button("move",-1,"上一种",null)+"第 "+(bits+1)+" 种，共 64 种"+button("move",1,"下一种",null);
    const pt=i=>[46+i%3*136,82+Math.floor(i/3)*123],collision=count.indexOf(2);
    let s=svg(364,287,"两个有向圈的乘积")+'<defs><marker id="bdTip" refX="8" refY="4" markerWidth="9" markerHeight="8" orient="auto" markerUnits="userSpaceOnUse"><path d="M0 0L9 4L0 8Z"/></marker></defs>';
    for(let i=0;i<6;i++){
      const [x,y]=pt(i),a=i<3?1:-1;
      for(const j of [(i+3)%6,i-i%3+(i+1)%3]){
        const v=i%3===j%3,
          path=v?"M"+(x+7*a)+" "+(y+23*a)+"v"+77*a:i%3!==2?"M"+(x+24)+" "+y+"h88":
            "M"+(x-12)+" "+(y-21*a)+"C"+(x-63)+" "+(y-89*a)+" 109 "+(y-89*a)+" 58 "+(y-21*a);
        s+='<path class="'+(p[i]===j?"bdSuccessor":"bdIdle")+'" d="'+path+'"'+(p[i]===j?' marker-end="url(#bdTip)"':"")+'/>';
      }
    }
    for(let i=0;i<6;i++){
      const a=pt(i);
      s+='<g class="'+(count[i]===2?"bdCollision":count[i]===0?"bdEmpty":"bdNode")+'" data-bd="pick" data-v="'+i+'" tabindex="0" role="button" aria-label="'+coord(i)+" → "+coord(p[i])+'"><circle cx="'+a[0]+'" cy="'+a[1]+'" r="23"/>'+label(a,coord(i))+'</g>';
    }
    $("bdGraph").innerHTML=s+"</svg>";
    $("bdResult").textContent=collision>=0?p.map((j,i)=>j===collision?coord(i):"").filter(Boolean).join(" 和 ")+" 都指向 "+coord(collision)+"。":
      "每个顶点都恰有一个前驱，得到"+(bits===0?"两个有向三角形。":"三个有向 2 圈。");
    $("bdOrder").innerHTML=p.map((j,i)=>'<span class="bdArrow">'+coord(i)+" → "+coord(j)+'</span>').join("　");
    $("bdHelp").textContent="点选一个顶点可换一条出弧。虚线圆表示没有前驱的顶点。";
  }
  function cubes(){
    const k=l/2,last=d-1,bit=last-pos,mask=(1<<bit)|(1<<last),binary=v=>v.toString(2).padStart(d,"0"),
      tour=data.belts[d-2][k-2].map(a=>start^a^((((a>>last)^(a>>bit))&1)?mask:0)),
      dest=tour[l-1],w=306,pt=(j,b)=>[b?240:66,21+j*34];
    $("bdChoices").innerHTML=menu("D","维数",2,5,d)+menu("L","圈长",4,1<<d,l,2)+menu("I","翻转第几位",1,d,pos+1);
    $("bdStep").innerHTML="起点　"+range(d).map(i=>button("digit",i,binary(start)[i],i===pos)).join("")+
      button("swap",0,"互换端点",null);
    $("bdResult").textContent="Q"+sub(d)+"　指定边 "+binary(start)+" — "+binary(dest);
    let s=svg(w,k*34+8,"经过指定边的长为 "+l+" 的圈");
    for(let i=0;i<k;i++){
      s+=line(pt(i,0),pt(i,1),!i?"bdJoin":i===k-1?"bdKept":"bdIdle");
      for(const b of [0,1]){
        const a=pt(i,b),index=b?l-1-i:i;
        if(i+1<k)s+=line(a,pt(i+1,b),"bdKept");
        s+='<g class="'+(!i?"bdTag":"bdNode")+'"><rect x="'+(a[0]-34)+'" y="'+(a[1]-12)+'" width="68" height="24" rx="6"/>'+
          label(a,binary(tour[index]))+label([b?w-14:14,a[1]],index+1,"bdRank")+'</g>';
      }
      if(!i||i===k-1)s+=label([w/2,pt(i,0)[1]],i?"→":"←","bdCross");
    }
    $("bdGraph").innerHTML=s+"</svg>";
    $("bdOrder").textContent="↓　"+k+" 个顶点　　"+k+" 个顶点　↑";
    $("bdHelp").textContent="点选起点中的一位可以翻转它。按两侧的序号走，最后沿指定边回到起点。";
  }
  function draw(){
    $("bdTabs").innerHTML=["图 7.18","两个有向圈","超立方体"].map((a,i)=>button("mode",i,a,mode===i)).join("");
    root.dataset.mode=mode;
    [rings,tori,cubes][mode]();
  }
  function act(el){
    const key=el.dataset.bd,v=+el.dataset.v;
    if(key==="mode")mode=v;
    if(key==="phase")before=!!v;
    if(key==="layer"){m+=v;before=false}
    if(key==="pick")bits^=1<<v;
    if(key==="mask")bits=v;
    if(key==="move")bits=(bits+64+v)%64;
    if(key==="digit")start^=1<<(d-1-v);
    if(key==="swap")start^=1<<(d-1-pos);
    draw();
    root.querySelector('[data-bd="'+key+'"][data-v="'+v+'"]')?.focus({preventScroll:true});
  }
  root.addEventListener("change",e=>{
    const z=+e.target.value,key=e.target.id;
    if(key==="bdM"){m=z;before=false}
    if(key==="bdN")n=z;
    if(key==="bdI")pos=z-1;
    if(key==="bdL")l=z;
    if(key==="bdD"){d=z;pos=Math.min(pos,d-1);l=Math.min(l,1<<d);start&=(1<<d)-1}
    draw();
    $(key)?.focus({preventScroll:true});
  });
  root.addEventListener("click",e=>{const el=e.target.closest("[data-bd]");if(el)act(el)});
  root.addEventListener("keydown",e=>{
    if(e.target.matches("g[data-bd]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}
  });
  draw();
}

const boxCutViews=new Map([
  ...["prop-7.4.1","text-7.4-slices","text-7.4-figure719","eq-7.4.1","eq-7.4.2","eq-7.4.3","eq-7.4.4","eq-7.4.7"].map(k=>[k,0]),
  ...["eq-7.4.6","text-7.4-counter","thm-7.4.2","cor-7.4.2","text-7.4-profiles"].map(k=>[k,1]),
  ...["text-7.4-cuts","thm-7.4.3","cor-7.4.3","problem-7.4.4"].map(k=>[k,2])]);
function boxCutPanel(){
  return '<figure class="viz" id="boxCutPanel"><div class="vizBar" id="bcModes"></div>'+
    '<div class="vizBar" id="bcSet"></div><div class="vizBar" id="bcPage"></div>'+
    '<div id="bcLegend"></div><div id="bcGraph"></div><div id="bcRead" aria-live="polite"></div>'+
    '<div id="bcLayers"></div><div id="bcMath"></div><figcaption>点选顶点，将它加入或移出 H。每条边代表两条反向弧。</figcaption></figure>';
}
function initBoxCut(id){
  const root=$("boxCutPanel"),data=db.boxCut,all=data.sets.map((_,i)=>i+1),
    points=[0,1,2,3,4,5,6,7],links=points.flatMap(i=>[[i,i%4===3?i-3:i+1],...(i<4?[[i,i+4]]:[])]),
    x=i=>i%4,y=i=>i>>2,tag=i=>"("+x(i)+","+y(i)+")",sub=i=>"₀₁₂₃"[i],
    set=a=>a.length?"{"+a.map(tag).join(", ")+"}":"∅",
    button=(k,v,t,active=null)=>'<button data-bc="'+k+'" data-v="'+v+'"'+(active===null?"":' aria-pressed="'+active+'"')+'>'+t+'</button>',
    pos=i=>[39+94*x(i),173-110*y(i)],start=boxCutViews.get(id);
  let mode=start,k=[1,228,1][start],scope=mode;
  function draw(){
    const [a,b,c,d]=data.sets[k-1],choices=[all,data.vertex,data.edge][scope],idx=choices.indexOf(k),
      has=i=>a.includes(i),part=i=>has(i)?"H":b.includes(i)?"S":"T",
      f=[0,1,2,3].find(j=>a.some(i=>x(i)===j)&&!a.some(i=>x(i)===(j+1)%4)),g=(f+1)%4,
      cross=(i,j)=>has(i)!==has(j),show=mode===0&&f!==undefined,
      sample=show?a.filter(i=>x(i)===f):[],first=i=>sample.some(t=>t===i||g+4*y(t)===i),
      sizes=(fn,n)=>Array.from({length:n},(_,t)=>b.filter(i=>fn(i)===t).length),
      sx=sizes(x,4),sy=sizes(y,2);
    $("bcModes").innerHTML=["图 7.19 的计数方法","式 (7.4.6) 的反例","边割计数"].map((t,i)=>button("mode",i,t,i===mode)).join("");
    $("bcSet").innerHTML=["全部点集","最小分离集","最小边割"].map((t,i)=>button("scope",i,t,i===scope)).join("")+
      button("rev",0,"取补集")+button("reset",0,"恢复");
    $("bcPage").innerHTML=button("move",-1,"上一个")+'<label>第 <select id="bcIndex" aria-label="点集序号">'+
      choices.map((t,i)=>'<option value="'+t+'"'+(i===idx?" selected":"")+'>'+(i+1)+'</option>').join("")+
      '</select> 个，共 '+choices.length+' 个</label>'+button("move",1,"下一个");
    $("bcLegend").innerHTML='<span class="bcMark">H　'+a.length+'</span><span class="bcTouch">外邻集 S　'+b.length+
      '</span><span>外部 H′　'+c.length+'</span><span>出弧　'+d.length+'</span>';
    let svg='<svg viewBox="0 0 360 236" role="group" aria-label="四边形与单边图的笛卡尔乘积">';
    for(const [i,j] of links){
      const [px,py]=pos(i),[qx,qy]=pos(j),wrap=Math.abs(i-j)===3,t=y(i)?-6:242,
        style=mode===2&&cross(i,j)?"bcCross":show&&first(i)&&first(j)&&x(i)!==x(j)?"bcActive":has(i)&&has(j)?"bcInner":"bcLine";
      svg+='<path class="'+style+'" d="M'+px+' '+py+(wrap?' C'+px+' '+t+' '+qx+' '+t+' ':' L')+qx+' '+qy+'"/>';
    }
    points.forEach(i=>{
      const [px,py]=pos(i),key=part(i),disabled=[0,255].includes(k^(1<<i));
      svg+='<g class="bc'+key+'" data-bc="node" data-v="'+i+'" role="button" aria-pressed="'+has(i)+'" aria-disabled="'+disabled+
        '" aria-label="'+tag(i)+' '+(key==="T"?"H′":key)+'" tabindex="0" transform="translate('+px+','+py+')"><circle r="26"/>'+
        '<text y="1">'+tag(i)+'</text></g>';
    });
    $("bcGraph").innerHTML=svg+"</svg>";
    const layer=(fn,j)=>a.filter(i=>fn(i)===j).length,
      table=(fn,items,title)=>'<table><thead><tr><th>'+title+'</th><th>|H|</th><th>|S|</th><th>|H′|</th></tr></thead><tbody>'+
        items.map((n,j)=>'<tr'+(mode===1&&fn===y&&n<2&&layer(fn,j)&&c.length&&f!==undefined?' class="bcSmall"':"")+'><th>'+
          (fn===y?"y":"x")+" = "+j+'</th><td>'+layer(fn,j)+'</td><td>'+n+'</td><td>'+c.filter(i=>fn(i)===j).length+'</td></tr>').join("")+'</tbody></table>';
    $("bcLayers").innerHTML=table(x,sx,"固定 x")+table(y,sy,"固定 y");
    $("bcRead").textContent="H = "+set(a);
    let note=c.length?(b.length===3?"S 是最小分离集。":"S = "+set(b)):"外部为空，删去外邻集后只剩 H。";
    if(mode===0&&show){
      note="x = "+f+"，x′ = "+g+"。加粗的边连接 Gₓ 和 Fₓ 中第二坐标相同的点。"+
        "|Gₓ| = |Fₓ| = "+sample.length+"，|Sₓ| + |Sₓ′| = "+sx[f]+" + "+sx[g]+" ≥ δ₂⁺ + 1 = 2。";
    }else if(mode===1&&f!==undefined&&c.length){
      const u=sy.findIndex((n,j)=>n<2&&layer(y,j));
      if(u!==-1)note+=" y = "+u+" 这一层没有 H′ 中的顶点，|S"+sub(u)+"| = "+sy[u]+" < κ₁ = 2。";
    }else if(mode===2){
      note="虚线表示割中的边。沿第一坐标有 "+d.filter(([i,j])=>x(i)!==x(j)).length+" 条，沿第二坐标有 "+
        d.filter(([i,j])=>y(i)!==y(j)).length+" 条。"+(d.length===3?"这是最小边割。":"最小边割只有 3 条边。");
    }
    $("bcMath").textContent=note;
  }
  function act(el){
    if(el.getAttribute("aria-disabled")==="true")return;
    const cmd=el.dataset.bc,v=+el.dataset.v;
    if(cmd==="mode"||cmd==="reset"){if(cmd==="mode")mode=v;scope=mode;k=[1,228,1][mode]}
    if(cmd==="scope"){
      scope=v;
      if(v)mode=v;
      const r=[all,data.vertex,data.edge][scope];if(!r.includes(k))k=r[0];
    }
    if(cmd==="node"||cmd==="rev"){
      k=cmd==="node"?k^(1<<v):255-k;
      if(![all,data.vertex,data.edge][scope].includes(k))scope=0;
    }
    if(cmd==="move"){const r=[all,data.vertex,data.edge][scope];k=r[(r.indexOf(k)+r.length+v)%r.length]}
    draw();
    root.querySelector('[data-bc="'+cmd+'"][data-v="'+v+'"]')?.focus({preventScroll:true});
  }
  root.addEventListener("click",e=>{const z=e.target.closest("[data-bc]");if(z)act(z)});
  root.addEventListener("keydown",e=>{if(e.target.matches("g[data-bc]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}});
  root.addEventListener("change",e=>{if(e.target.id==="bcIndex"){k=+e.target.value;draw();$("bcIndex").focus({preventScroll:true})}});
  draw();
}

const boxRingViews=new Map([
  ["ex-7.4.2",0],["text-7.4-figure720",0],["text-7.4-oddprism",1],["text-7.4-prismwalk",1]
]);
function boxRingPanel(){
  return '<figure class="viz" id="boxRingPanel"><div id="brMode" class="vizBar"></div>'+
    '<div id="brTabs" class="vizBar"></div><div id="brMath"></div>'+
    '<div id="brGraph"></div><div class="vizBar" id="brActions"></div>'+
    '<div id="brResult" aria-live="polite"></div><div id="brRoute"></div>'+
    '<figcaption id="brCaption"></figcaption></figure>';
}
function initBoxRing(id){
  const root=$("boxRingPanel"),range=n=>Array.from({length:n},(_,i)=>i),
    button=(key,num,t,active=null,off=false)=>'<button data-br="'+key+'" data-i="'+num+'"'+
      (active===null?"":' aria-pressed="'+active+'"')+(off?" disabled":"")+'>'+t+'</button>',
    tag=i=>String(Math.floor(i/n))+(i%n),pair=i=>"("+Math.floor(i/n)+","+(i%n)+")",
    getIdx=()=>db.boxRing[n-3],route=()=>[...getIdx()[direct?"directed":"undirected"],direct&&n%2?n:0];
  let n=5,direct=!!boxRingViews.get(id),auto=direct,path=[0],step=auto?10:0;
  function draw(){
    const choices=getIdx().moves,seq=auto?route().slice(0,step+1):path,
      a=seq.at(-1),b=seq.at(-2),legal=choices[a].slice(1,direct?3:4),
      dirs=["","10","01","0"+(n-1)],tips=["","换圈","顺时针","逆时针"],
      name=i=>tips[i]+" "+dirs[i],action=b===undefined?0:choices[b].indexOf(a),
      notes=seq.slice(1).map((v,i)=>[seq[i],v]),
      part=(i,j)=>notes.some(([x,y])=>x===i&&y===j||!direct&&x===j&&y===i),
      done=auto&&step===2*n;
    $("brMode").innerHTML=button("direct",0,n===5?"图 7.20(a)　无向":"无向",!direct)+
      button("direct",1,n===5?"图 7.20(b)　有向":"有向",direct)+
      '<label>圈长 n <select id="brSize">'+range(8).map(i=>'<option'+(n===i+3?" selected":"")+'>'+(i+3)+'</option>').join("")+'</select></label>';
    $("brTabs").innerHTML=button("auto",0,"逐步相加",!auto)+button("auto",1,"查看路线",auto);
    $("brMath").textContent="S = {"+dirs.slice(1,direct?3:4).join(", ")+"}　　ℤ₂ × ℤ"+String(n).replace(/\d/g,i=>"₀₁₂₃₄₅₆₇₈₉"[i]);
    const pt=i=>{
      const t=2*Math.PI*(i%n)/n,r=i<n?150:84;
      return [176+r*Math.sin(t),176-r*Math.cos(t)];
    };
    let svg='<svg viewBox="0 0 352 352" role="group" aria-label="两个圈的笛卡尔乘积">';
    function link(i,j,both){
      const [x,y]=pt(i),[u,v]=pt(j),len=Math.hypot(x-u,y-v),theta=Math.atan2(v-y,u-x)*180/Math.PI,
        hit=part(i,j),hot=!auto&&((i===a&&legal.includes(j))||(!direct&&j===a&&legal.includes(i))),
        last=b===i&&j===a||!direct&&i===a&&b===j,
        cls=last?"brFinal":hit?"brUsed":hot?"brCan":"brBase",end=len-18;
      svg+='<g class="'+cls+'" transform="translate('+x+' '+y+') rotate('+theta+')"><line x1="18" y1="'+(both?4:0)+'" x2="'+end+'" y2="'+(both?4:0)+'"/>';
      if(direct)svg+='<path d="M0 0 L-8 -4 L-8 4 Z" transform="translate('+(end-1)+' '+(both?4:0)+')"/>';
      svg+='</g>';
    }
    for(const [i,j,k] of choices){
      if(direct||i<n)link(i,j,direct);
      link(i,k,false);
    }
    for(const i of range(2*n)){
      const active=i===a,visited=seq.includes(i),p=pt(i);
      svg+='<g class="brNode '+(active?"brNow":!auto&&legal.includes(i)?"brDest":visited?"brPast":"")+'" '+
        (auto?"":'role="button" data-br="pick" data-i="'+i+'" tabindex="0" aria-label="起点 '+tag(i)+'" aria-pressed="'+active+'" ')+
        'transform="translate('+p.join(" ")+')"><circle r="17"/><text y="1">'+tag(i)+'</text></g>';
    }
    $("brGraph").innerHTML=svg+"</svg>";
    $("brActions").innerHTML=(auto?"":legal.map((_,j)=>button("add",j+1,name(j+1))).join(""))+
      button("back",0,"退一步",null,seq.length===1)+(auto?button("advance",0,"下一步",null,done)+button("finish",0,"走完",null,done):"")+button("reset",0,"从头开始");
    $("brResult").textContent=(action?tag(b)+" + "+dirs[action]+" = "+tag(a):"起点 "+tag(a))+
      "　　已走 "+(seq.length-1)+" 步　　已访问 "+new Set(seq).size+" 个顶点";
    $("brRoute").textContent=seq.map(tag).join(" → ");
    let note;
    if(!auto)note="点选顶点可改变起点，点选步长可以继续走。第一坐标按模 2 计算，第二坐标按模 "+n+" 计算。";
    else if(done)note=a===0?"经过全部顶点，回到起点。":"回到第一列时到达 "+pair(a)+"，与起点不同。两个有向圈的长度互素，没有 Hamilton 有向圈。";
    else note=direct?"每到新的一列，先换圈，再顺时针走一步。":"先沿外圈走，再沿内圈反向走。";
    $("brCaption").textContent=note;
  }
  function act(el){
    const k=el.dataset.br,v=+el.dataset.i;
    if(k==="direct"||k==="auto"){
      if(k==="direct")direct=!!v;else auto=!!v;
      path=[0];step=auto?2*n:0;
    }
    if(k==="pick")path=[v];
    if(k==="add")path.push(getIdx().moves[path.at(-1)][v]);
    if(k==="reset"){path=[path[0]];step=0}
    if(k==="back"){if(auto)step--;else path.pop()}
    if(k==="advance")step++;
    if(k==="finish")step=2*n;
    draw();
    root.querySelector('[data-br="'+k+'"][data-i="'+v+'"]')?.focus({preventScroll:true});
  }
  root.addEventListener("change",e=>{
    if(e.target.id==="brSize"){n=+e.target.value;path=[0];step=auto?2*n:0;draw();$("brSize").focus({preventScroll:true})}
  });
  root.addEventListener("click",e=>{const el=e.target.closest("[data-br]");if(el)act(el)});
  root.addEventListener("keydown",e=>{if(e.target.matches("g[data-br]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}});
  draw();
}

const swapShowViews=new Map([
  ["def-7.4-p320-1",7],["def-7.4-p320-2",11],["thm-7.4.6",7],["cor-7.4.6.1",7],
  ["cor-7.4.6.2",33],["text-7.4-parity",11],["text-7.4-swapiso",11],
  ["text-7.4-swapmeet",33],["text-7.4-swapthree",7],["text-7.4-swaptable",11],
  ["text-7.4-swaprestore",63],["text-7.4-rename",33]
]);
function swapShowPanel(){
  return '<figure id="swapShowPanel" class="viz"><div class="vizBar" id="swQuick"></div>'+
    '<div id="swControl" class="vizBar"></div><div id="swEdges" class="vizBar"></div>'+
    '<div id="swCompare" class="vizBar"></div><div id="swBoards"></div>'+
    '<div id="swCounts" aria-live="polite"></div><div id="swExplain"></div>'+
    '<div id="swTable"></div><figcaption id="swHelp"></figcaption></figure>';
}
function initSwapShow(id){
  const root=$("swapShowPanel"),{pairs,sets,rows}=db.swapShow,
    products=new Map(rows.map(row=>[row[0].join(""),row.slice(1).map(p=>p.join(""))])),
    names=products.get("1234"),all=[0,1,2,3],tag=i=>"("+(pairs[i][0]+1)+" "+(pairs[i][1]+1)+")",
    btn=(k,i,t,a=null,off=false)=>'<button data-sw="'+k+'" data-i="'+i+'"'+
      (a===null?"":' aria-pressed="'+a+'"')+(off?' disabled':'')+'>'+t+'</button>',
    presets=[[33,"两条不相邻的边"],[11,"三角形"],[7,"星"],[63,"全选"],[0,"清空"]];
  let mask=swapShowViews.get(id),pick=sets[mask].slice(0,3);
  function draw(){
    const edges=sets[mask],sel=pick.slice().sort((a,b)=>a-b),many=pick.length>=2,
      allMeet=sel.every(i=>sel.every(j=>pairs[i].some(a=>pairs[j].includes(a)))),
      shared=all.filter(a=>many&&sel.every(i=>pairs[i].includes(a))),
      table=sel.map(i=>products.get(names[i])),common=many?[...products.keys()].filter(
        v=>table.every(p=>edges.some(j=>p[j]===v))).sort():[],
      pt=[[34,36],[186,36],[186,188],[34,188]];
    $("swQuick").innerHTML=presets.map(([m,t])=>btn("preset",m,t,m===mask)).join("");
    $("swControl").innerHTML=btn("prev",0,"上一个")+'<label>对换集 <select id="swMask">'+sets.map(
      (_,i)=>'<option value="'+i+'"'+(mask===i?" selected":"")+'>'+(i+1)+' / 64</option>').join("")+
      '</select></label>'+btn("next",0,"下一个");
    $("swEdges").innerHTML="S　"+pairs.map((_,i)=>btn("edge",i,tag(i),edges.includes(i))).join("");
    $("swCompare").innerHTML="比较的对换　"+(edges.length?edges.map(i=>btn("take",i,tag(i),sel.includes(i),sel.includes(i)&&sel.length<=2)).join(""):"∅");
    let base='<svg viewBox="0 0 220 224" role="img" aria-label="对换图">';
    edges.forEach(i=>{
      const [p,q]=pairs[i].map(j=>pt[j]);
      base+='<line class="'+(sel.includes(i)?"swBold":"")+'" x1="'+p[0]+'" y1="'+p[1]+'" x2="'+q[0]+'" y2="'+q[1]+'"/>';
    });
    pt.forEach(([x,y],i)=>base+='<g class="'+(shared.includes(i)?"swJoint":"")+'" transform="translate('+x+' '+y+')"><circle r="17"/><text y="1">'+(i+1)+'</text></g>');
    const y=(n,i)=>112+(i-(n-1)/2)*68,
      node=(x,v,t,c="")=>'<g class="'+c+'" transform="translate('+x+' '+v+')"><rect x="-32" y="-16" width="64" height="32" rx="6"/><text y="1">'+t+'</text></g>';
    let right='<svg viewBox="0 0 250 224" role="img" aria-label="所选对换与公共邻点">';
    for(const [i] of sel.entries())for(const [j,v] of common.entries()){
      right+='<line x1="44" y1="'+y(sel.length,i)+'" x2="206" y2="'+y(common.length,j)+'" class="'+(v==="1234"?"":"swBold")+'"/>';
    }
    sel.forEach((i,j)=>right+=node(44,y(sel.length,j),names[i]));
    common.forEach((v,i)=>right+=node(206,y(common.length,i),v,v==="1234"?"swUnit":"swJoint"));
    $("swBoards").innerHTML='<div>对换图　T<sub>S</sub>'+base+'</svg></div><div>对换 Cayley 图中的公共邻点'+right+'</svg></div>';
    $("swCounts").innerHTML=many?"<span>公共端点 "+(shared.length?shared[0]+1:"∅")+"</span><span>除单位元外的公共邻点数 "+(common.length-1)+"</span>":"请选择至少两个对换。";
    $("swExplain").textContent=!many?"":sel.length===2?
      (shared.length?"两条边相邻。":"两条边不相邻。"):shared.length?
      "这三条边有公共端点。":allMeet?"三条边两两相邻，但没有公共端点。":"其中有两条边不相邻。";
    $("swTable").innerHTML=!many?"":'<table><thead><tr><th>公共邻点</th>'+sel.map(i=>'<th>'+names[i]+'</th>').join("")+
      '</tr></thead><tbody>'+common.map(v=>'<tr><th>'+v+'</th>'+table.map(r=>'<td>'+tag(r.indexOf(v))+'</td>').join("")+'</tr>').join("")+'</tbody></table>';
    $("swHelp").textContent="在 S 中点选对换即可加边或删边。再选两个或三个对换，查看公共邻点。对换图中加粗的边表示选中的对换。四位数依次列出置换在 1、2、3、4 上的值。表中各列的置换右乘格内的对换，就得到该行的公共邻点。";
  }
  function change(m){mask=(m+64)%64;pick=sets[mask].slice(0,3);draw()}
  root.addEventListener("change",e=>{
    if(e.target.id==="swMask"){change(+e.target.value);$("swMask").focus({preventScroll:true})}
  });
  root.addEventListener("click",e=>{
    const t=e.target.closest("[data-sw]");if(!t)return;
    const k=t.dataset.sw,i=+t.dataset.i;
    if(k==="take"){
      if(pick.includes(i))pick=pick.filter(j=>j!==i);
      else pick=[...pick.slice(-2),i];
      draw();
    }else if(k==="edge"){
      mask^=1<<i;pick=pick.filter(j=>sets[mask].includes(j));
      for(const j of sets[mask])if(pick.length<2&&!pick.includes(j))pick.push(j);
      draw();
    }else change(k==="preset"?i:mask+(k==="next"?1:-1));
    root.querySelector('[data-sw="'+k+'"][data-i="'+i+'"]')?.focus({preventScroll:true});
  });
  draw();
}

const altNetViews=new Map([
  ["def-7.4-p320-3",2],["def-7.4-p320-4",1],["def-7.4-p320-6",0],["def-7.4-p320-7",0],
  ["ex-7.4.3",1],["ex-7.4.4",2],["text-7.4-figure721",1],["text-7.4-paired",1],["text-7.4-sharedsteps",2]
]);
function altNetPanel(){
  return '<figure id="altNetPanel" class="viz"><div id="anModes" class="vizBar"></div>'+
    '<div id="anSummary"></div><div id="anPlot"></div><div id="anSteps" class="vizBar"></div>'+
    '<div id="anRead" aria-live="polite"></div><div id="anActions" class="vizBar"></div>'+
    '<figcaption id="anCaption"></figcaption></figure>';
}
function initAltNet(id){
  const el=$("altNetPanel"),{small,large,steps,triangle}=db.altNet,
    layouts=[[[150,36],[40,191],[260,191]],
      [[228,174],[164,256],[292,256],[228,105],[151,27],[305,27],[38,331],[137,331],[100,414],[418,331],[319,331],[356,414]],
      [[228,103],[127,290],[329,290],[228,353],[127,424],[329,424],[329,27],[329,165],[418,228],[127,27],[127,165],[38,228]]],
    ops=["(1 2 3)","(1 3 2)","(1 2)(3 4)","(1 2 4)","(1 4 2)"],
    tabs=["AN₃ = AG₃","AN₄","AG₄"],keys=[[0,1],[0,1,2],[0,1,3,4]],
    btn=(k,i,t,a=null,off=false)=>'<button data-an="'+k+'" data-i="'+i+'"'+
      (a===null?"":' aria-pressed="'+a+'"')+(off?" disabled":"")+'>'+t+'</button>';
  let mode=altNetViews.get(id),path=[0],last=null;
  function draw(){
    const table=mode?steps:triangle,labels=(mode?large:small).map(p=>p.join("")),
      pos=layouts[mode],moves=keys[mode],cur=path.at(-1),nbrs=moves.map(j=>table[cur][j]);
    $("anModes").innerHTML="图 7.21　"+tabs.map((s,i)=>btn("mode",i,s,i===mode)).join("");
    $("anSummary").textContent="顶点数 "+pos.length+"　　边数 "+(pos.length*moves.length/2)+"　　度 "+moves.length;
    let svg='<svg viewBox="0 0 '+(mode?'456 450':'300 225')+'" class="'+(mode?"anBig":"anSmall")+
      '" role="group" aria-label="'+tabs[mode]+'">',hot="";
    for(let i=0;i<pos.length;i++)for(const j of moves){
      const h=table[i][j];if(h<=i)continue;
      const edge='<line x1="'+pos[i][0]+'" x2="'+pos[h][0]+'" y1="'+pos[i][1]+'" y2="'+pos[h][1]+'"/>';
      if(i===cur||h===cur)hot+=edge;else svg+=edge;
    }
    svg+='<g class="anActive">'+hot+'</g>';
    pos.forEach(([x,y],i)=>{
      const c=i===cur?"anCurrent":nbrs.includes(i)?"anNear":"";
      svg+='<g role="button" data-an="start" data-i="'+i+'" tabindex="0" aria-label="起点 '+labels[i]+
        '" aria-pressed="'+(i===cur)+'" class="'+c+'" transform="translate('+x+' '+y+')">'+
        '<rect x="-31" y="-17" width="62" height="34" rx="7"/><text y="1">'+labels[i]+'</text></g>';
    });
    $("anPlot").innerHTML=svg+"</svg>";
    $("anSteps").innerHTML=moves.map(j=>btn("move",j,'<span>'+ops[j]+'</span><b>→ '+labels[table[cur][j]]+'</b>')).join("");
    $("anRead").textContent=(last===null?"当前顶点 "+labels[cur]:labels[path.at(-2)]+" · "+ops[last]+" = "+labels[cur])+
      "　　已走 "+(path.length-1)+" 步";
    $("anActions").innerHTML=btn("back",0,"退一步",null,path.length===1)+btn("one",0,"返回单位元");
    $("anCaption").textContent="点选顶点可改变起点。粗线标出与当前顶点关联的边。选择一个生成元，右乘后沿相应的边走一步。"+
      (mode?"切换 AN₄ 和 AG₄ 时，当前顶点仍表示同一个偶置换。":"两个生成元互为逆元。");
  }
  function act(t){
    const k=t.dataset.an,i=+t.dataset.i;
    last=null;
    if(k==="mode"){path=[mode&&i?path.at(-1):0];mode=i}
    if(k==="start")path=[i];
    if(k==="one")path=[0];
    if(k==="back")path.pop();
    if(k==="move"){last=i;path.push((mode?steps:triangle)[path.at(-1)][i])}
    draw();el.querySelector('[data-an="'+k+'"][data-i="'+i+'"]')?.focus({preventScroll:true});
  }
  el.addEventListener("click",e=>{const t=e.target.closest("[data-an]");if(t)act(t)});
  el.addEventListener("keydown",e=>{if(e.target.matches("g[data-an]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}});
  draw();
}

const swapFamilyViews=new Map([
  ["def-7.4-p321-1",0],["def-7.4-p321-2",1],["def-7.4-p322-1",2],["def-7.4-p322-2",3],["def-7.4-p322-3",4],
  ["ex-7.4.5",0],["text-7.4-figure722",0],["text-7.4-figure723",1],["text-7.4-figure724",2],
  ["text-7.4-swapsquare",2],["text-7.4-swaplabel",1],["text-7.4-swapfamily",4]
]);
function swapFamilyPanel(){
  return '<figure class="viz" id="swapFamilyPanel"><div id="sfModes" class="vizBar"></div>'+
    '<div id="sfParams" class="vizBar"></div><div id="sfSummary"></div><div id="sfPlot"></div>'+
    '<div id="sfMoves" class="vizBar"></div><div id="sfRead" aria-live="polite"></div>'+
    '<div id="sfActions" class="vizBar"></div><figcaption id="sfHelp"></figcaption></figure>';
}
function initSwapFamily(id){
  const el=$("swapFamilyPanel"),d=db.swapFamily,all=db.swapShow,
    tabs=["图 7.22 星图","图 7.23 泡泡图","图 7.24 广义星图","泡泡圈图","完全对换图"],
    btn=(k,i,t,a=null,o=false)=>'<button data-sf="'+k+'" data-i="'+i+'"'+(a===null?"":' aria-pressed="'+a+'"')+(o?" disabled":"")+'>'+t+'</button>',
    hex=[[158,28],[273,92],[273,215],[158,279],[43,215],[43,92]],
    faces=["1234 2134 3124 1324 2314 3214","4231 2431 3421 4321 2341 3241",
      "3412 1432 4132 3142 1342 4312","2413 1423 4123 2143 1243 4213"],
    bubbles={4123:[454,45],1423:[370,94],4213:[538,94],1243:[370,177],2413:[538,177],2143:[454,226],
      1234:[331,265],2134:[418,310],1324:[244,310],1342:[139,310],1432:[85,243],4132:[38,310],
      4312:[38,410],3142:[139,410],3124:[244,410],2314:[418,410],3412:[85,477],3214:[331,455],
      2341:[454,494],3241:[370,543],2431:[538,543],3421:[370,626],4231:[538,626],4321:[454,675]},
    ring=["1234 1324 4321 4231","3412 2413 2143 3142","2134 2431 3421 3124","4312 1342 1243 4213"],
    extra="1432 2314 1423 2341 4123 3241 4132 3214".split(" "),
    conj=(p,a,b)=>[...p].map((_,i)=>p[i===a?b:i===b?a:i]).map(x=>+x===a+1?b+1:+x===b+1?a+1:x).join(""),
    repr=p=>mode===3?conj(p,1,2):mode===2&&k===3?conj(p,0,3):p;
  let mode=swapFamilyViews.get(id),n=id==="text-7.4-swaplabel"?3:4,k=2,big=false,hide=false,
    path=[n===3?"123":"1234"],last="",moves=[],steps,labels,pairs;
  function coords(){
    const pos={};
    if(n===2)return [300,96,mode===0?{21:[48,48],12:[252,48]}:{12:[48,48],21:[252,48]}];
    if(n===3){
      (mode===0?d.star:d.bubble).forEach((i,j)=>pos[labels[i]]=hex[j]);
      return [316,307,pos];
    }
    if(mode===0||mode===2&&k!==2){
      faces.forEach((s,j)=>s.split(" ").forEach((p,i)=>{
        pos[repr(p)]=[40+(j%2)*412+[94,188,188,94,0,0][i],30+(j>=2?355:0)+[0,79,166,245,166,79][i]];
      }));
      return [680,660,pos];
    }
    if(mode===1)return [682,720,bubbles];
    if(mode===4){
      const counts=[0,0];
      labels.forEach(p=>{
        let s=0;
        for(let i=0;i<4;i++)for(let j=0;j<i;j++)if(p[i]<p[j])s=1-s;
        pos[p]=[s?402:42,32+counts[s]++*49];
      });
      return [444,603,pos];
    }
    ring.forEach((s,j)=>s.split(" ").forEach((p,i)=>{
      const r=236-j*59;
      pos[repr(p)]=[370+(i===0||i===3?-r:r),340+(i<2?-r:r)];
    }));
    extra.forEach((p,i)=>pos[repr(p)]=[370+[-93,93,331,331,93,-93,-331,-331][i],340+[-312,-312,-88,88,312,312,88,-88][i]]);
    return [740,680,pos];
  }
  function draw(){
    const rows=n===2?d.two:n===3?d.three:all.rows,cur=path.at(-1),
      which=mode!==2?mode:k===1?0:k===2?2:5,
      title=mode===2?"GS₄,"+"₀₁₂₃"[k]:["S","B","","MB","CT"][mode]+"₀₁₂₃₄"[n];
    labels=rows.map(r=>r[0].join(""));
    steps=Object.fromEntries(rows.map((r,i)=>[labels[i],r.slice(1).map(a=>a.join(""))]));
    pairs=all.pairs.filter(([a,b])=>b<n).map(([a,b])=>"("+(a+1)+","+(b+1)+")");
    moves=n===2?[0]:n===3?(mode?[0,2]:[0,1]):all.sets[d.masks[which]];
    const nbrs=moves.map(j=>steps[cur][j]),[w,h,pos]=coords(),
      match=n===3||n===4&&(which===2||which===3),
      partner=n===3?conj(cur,0,1):conj(cur,1,2);
    $("sfModes").innerHTML=tabs.map((s,i)=>btn("mode",i,s,mode===i)).join("");
    $("sfParams").innerHTML=(mode<2?[2,3,4].map(i=>btn("n",i,"n = "+i,n===i)).join(""):
      mode===2?[1,2,3].map(i=>btn("k",i,"k = "+i,k===i)).join(""):"")+
      (n===4?btn("size",0,big?"还原":"放大",big)+btn("hide",0,"只看关联边",hide):"");
    $("sfSummary").textContent=title+"　顶点数 "+labels.length+"　边数 "+labels.length*moves.length/2+"　度 "+moves.length;
    let svg='<svg viewBox="0 0 '+w+' '+h+'" style="max-width:'+w+'px;'+(big?'min-width:'+w+'px':'')+'" role="group" aria-label="'+title+'">',hot="";
    const curves=which===1?{"4123-4132":"Q42 -58 38 310","4213-4231":"Q780 360 538 626","4312-4321":"Q42 778 454 675"}:
      which===0||which===5?{"2134-4132":"Q430 330 228 551","1243-3241":"Q250 330 452 109"}:{};
    for(const a of labels)for(const j of moves){
      const b=steps[a][j];if(a>b)continue;
      const on=a===cur||b===cur;if(hide&&!on)continue;
      let p=a,q=b;
      if(repr(a)>repr(b)){p=b;q=a}
      const curve=n===4&&curves[repr(p)+"-"+repr(q)];
      const edge='<path d="M'+pos[p].join(" ")+" "+(curve||"L"+pos[q].join(" "))+'"/>';
      if(on)hot+=edge;else svg+=edge;
    }
    svg+='<g class="sfHot">'+hot+'</g>';
    for(const p of labels){
      svg+='<g role="button" aria-label="起点 '+p+'" aria-pressed="'+(cur===p)+'" tabindex="0" data-sf="start" data-i="'+p+
        '" class="'+(p===cur?"sfHere":nbrs.includes(p)?"sfNear":"")+'" transform="translate('+pos[p].join(" ")+')">'+
        '<rect x="-33" y="-17" width="66" height="34" rx="6"/><text y="1">'+p+'</text></g>';
    }
    $("sfPlot").innerHTML=svg+"</svg>";
    if(big)$("sfPlot").scrollLeft=pos[cur][0]-$("sfPlot").clientWidth/2;
    $("sfMoves").innerHTML=moves.map((j,i)=>btn("move",j,pairs[j]+'<b>→ '+nbrs[i]+'</b>')).join("");
    $("sfRead").textContent=(last?path.at(-2)+" · "+last+" = "+cur:"当前顶点 "+cur)+"　已走 "+(path.length-1)+" 步";
    $("sfActions").innerHTML=btn("back",0,"退一步",null,path.length===1)+btn("one",0,"返回单位元")+
      (match?btn("match",0,"对应到 "+(n===3?(mode?"S₃":"B₃"):(mode===2?"MB₄":"GS₄,₂"))+" 的 "+partner):"");
    $("sfHelp").textContent="点选一个顶点可改变起点。选择一个对换，将置换中相应的两项互换。粗线标出与当前顶点关联的边。"+
      (match?"按同构重排后，两图中位置相同的顶点互相对应。":"")+(hide?"其余的边已隐藏。":"");
  }
  function act(b){
    const a=b.dataset.sf,i=+b.dataset.i,cur=path.at(-1);
    last="";
    if(a==="mode"){mode=i;if(i>=2)n=4;path=[cur.length===n?cur:"1234"];hide=false}
    if(a==="match"){mode=n===3?1-mode:5-mode;k=2;path=[n===3?conj(cur,0,1):conj(cur,1,2)]}
    if(a==="n"){n=i;path=["1234".slice(0,n)];hide=false;big=false}
    if(a==="k"){k=i;path=[cur]}
    if(a==="start")path=[b.dataset.i];
    if(a==="one")path=["1234".slice(0,n)];
    if(a==="back")path.pop();
    if(a==="size")big=!big;
    if(a==="hide")hide=!hide;
    if(a==="move"){last=pairs[i];path.push(steps[cur][i])}
    draw();el.querySelector('[data-sf="'+a+'"][data-i="'+i+'"]')?.focus({preventScroll:true});
  }
  el.addEventListener("click",e=>{const b=e.target.closest("[data-sf]");if(b)act(b)});
  el.addEventListener("keydown",e=>{if(e.target.matches("g[data-sf]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}});
  draw();
}

const tetraPositions=[[237,43],[363,43],[300,135],[50,412],[176,412],[113,506],[300,233],[237,325],[363,325],[424,412],[487,506],[550,412]];
const portNetViews=new Map([
  ["def-7.4-p323-1",0],["text-7.4-labelling",0],["text-7.4-repladj",1],["text-7.4-replsize",1],
  ["text-7.4-replconnected",1],["text-7.4-figure725",0],["text-7.4-figure726",1],
  ["text-7.4-tetrahedron",2],["text-7.4-reclique",1]
]);
function portNetPanel(){
  return '<figure id="portNetPanel" class="viz"><div class="vizBar" id="pnTabs"></div>'+
    '<div class="vizBar" id="pnMode"></div><div id="pnPlot"></div>'+
    '<div id="pnInfo" aria-live="polite"></div><div id="pnActions" class="vizBar"></div>'+
    '<figcaption id="pnHelp"></figcaption></figure>';
}
function initPortNet(id){
  const root=$("portNetPanel"),data=db.portNet,an=db.altNet,
    btn=(k,i,t,a=null)=>'<button data-pn="'+k+'" data-i="'+i+'"'+(a===null?"":' aria-pressed="'+a+'"')+'>'+t+'</button>',
    names=["x","y","z","u"],number=(x,i)=>3*x+i,across=a=>number(...data.other[Math.floor(a/3)][a%3]),
    coords=tetraPositions,
    hubs=[[300,42],[55,445],[300,308],[545,445]],edges=Array.from({length:12},(_,i)=>i).filter(i=>i<across(i)),
    tuple=a=>"("+names[Math.floor(a/3)]+","+a%3+")",index=a=>data.labels[Math.floor(a/3)][a%3],
    digits=a=>an.large[index(a)].join(""),words=["(1,2,3)","(1,3,2)","(1,2)(3,4)"],
    pos=(i,r)=>[230+r*Math.cos(Math.PI*i/3),210-r*Math.sin(Math.PI*i/3)];
  let local=portNetViews.get(id)===0,show=portNetViews.get(id)===2?2:1,at=0,port=0;
  function draw(){
    const before=show===0,perm=show===2,x=Math.floor(at/3),other=across(at),y=Math.floor(other/3);
    $("pnTabs").innerHTML=btn("tab",0,"图 7.25",local)+btn("tab",1,"图 7.26",!local);
    $("pnMode").innerHTML=btn("mode",0,"替代前",before)+btn("mode",1,local?"替代后":"替代后 · 顶点编号",show===1)+
      (local?"":btn("mode",2,"替代后 · 偶置换",perm));
    let lines="",hot="",nodes="",text="",help="",controls="";
    const line=([u,v],[r,s],active,cls="")=>{
      const path='<line class="'+cls+'" x1="'+u+'" y1="'+v+'" x2="'+r+'" y2="'+s+'"/>';
      if(active)hot+=path;else lines+=path;
    };
    const node=([u,v],s,i,sel,near,r=0)=>{
      nodes+='<g transform="translate('+u+' '+v+')" class="'+(sel?"pnHere":near?"pnNear":"")+'"'+
        (i===null?"":' role="button" tabindex="0" aria-label="顶点 '+s+'" aria-pressed="'+sel+'" data-pn="point" data-i="'+i+'"')+
        '>'+(r?'<circle r="'+r+'"/>':'<rect x="-42" y="-22" width="84" height="44" rx="10"/>')+
        '<text y="1">'+s+'</text></g>';
    };
    if(local){
      data.local.forEach((ns,i)=>{
        line(before?[230,210]:pos(i,122),pos(i,213),i===port,"pnLink");
        if(!before)for(const j of ns)if(i<j)line(pos(i,122),pos(j,122),i===port||j===port);
        node(pos(i,before?126:122),i,i,port===i,!before&&ns.includes(port),24);
      });
      if(before)node([230,210],"x",null,false,false,26);
      text=before?"顶点 x　关联边编号 "+port:"顶点 (x,"+port+")　副本内的邻点 "+data.local[port].join("、")+"　度 5";
      controls=data.local.map((_,i)=>btn("port",i,i,i===port)).join("");
      help="选择一个编号，查看替代前后同一条边的位置。"+(before?"":"粗线标出与所选顶点关联的五条边。");
    }else{
      if(before){
        for(const a of edges){
          const b=across(a),from=hubs[Math.floor(a/3)],to=hubs[Math.floor(b/3)];
          line(from,to,a===at||b===at);
          for(const [c,m,n] of [[a,from,to],[b,to,from]]){
            const len=Math.hypot(m[0]-n[0],m[1]-n[1]);
            node(m.map((z,i)=>z+(n[i]-z)*78/len),c%3,c,c===at,c===other,16);
          }
        }
        hubs.forEach((p,i)=>node(p,names[i],null,false,false,23));
        text="边 "+names[x]+names[y]+"　在 "+names[x]+" 处编号为 "+at%3+"，在 "+names[y]+" 处编号为 "+other%3;
        controls=edges.map(i=>btn("edge",i,names[Math.floor(i/3)]+names[Math.floor(across(i)/3)],at===i||other===i)).join("");
        help="点选边两端的编号，可查看这条边在替代后连接哪两个顶点。";
      }else{
        const around=an.steps[index(at)].slice(0,3).map(j=>data.labels.flat().indexOf(j));
        for(const a of edges)line(coords[a],coords[across(a)],a===at||across(a)===at,"pnLink");
        coords.forEach((p,a)=>{
          for(let j=a+1;j<3*(Math.floor(a/3)+1);j++)line(p,coords[j],a===at||j===at);
          node(p,perm?digits(a):tuple(a),a,a===at,around.includes(a));
        });
        text="当前顶点 "+tuple(at)+" ↔ "+digits(at)+"　另一副本中的邻点 "+tuple(other)+" ↔ "+digits(other);
        controls=around.map((i,j)=>btn("step",j,'<span>右乘 '+words[j]+'</span><b>'+tuple(i)+' ↔ '+digits(i)+'</b>')).join("");
        help="点选一个顶点，可查看它的三个邻点和相应的偶置换。右乘 (1,2)(3,4) 可走到另一个三角形。";
      }
    }
    $("pnPlot").innerHTML='<svg viewBox="0 0 '+(local?"460 420":before?"600 500":"600 550")+
      '" role="group" aria-label="'+(local?"顶点 x 的关联边":before?"K₄ 的边和编号":"截顶四面体图")+'">'+lines+
      '<g class="pnStrong">'+hot+'</g>'+nodes+'</svg>';
    $("pnInfo").textContent=text;
    $("pnActions").innerHTML=controls;
    $("pnHelp").textContent=help;
  }
  function act(b){
    const k=b.dataset.pn,i=+b.dataset.i;
    if(k==="tab"){local=i===0;show=1}
    if(k==="mode")show=i;
    if(k==="port"||local&&k==="point")port=i;
    if(k==="edge"||!local&&k==="point")at=i;
    if(k==="step")at=data.labels.flat().indexOf(an.steps[index(at)][i]);
    draw();root.querySelector('[data-pn="'+k+'"][data-i="'+i+'"]')?.focus({preventScroll:true});
  }
  root.addEventListener("click",e=>{const b=e.target.closest("[data-pn]");if(b)act(b)});
  root.addEventListener("keydown",e=>{if(e.target.matches("g[data-pn]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}});
  draw();
}

const portCutViews=new Map([
  ["problem-7.4.6",1],["text-7.4-portlayers",3],["text-7.4-portsplit",2],
  ["text-7.4-portsharp",1],["text-7.4-portcuts",0],["text-7.4-portmin",1]
]);
function portCutPanel(){
  return '<figure class="viz" id="portCutPanel"><div id="pcutModes" class="vizBar"></div>'+
    '<div id="pcutStep" class="vizBar"></div><div id="pcutInfo" aria-live="polite"></div>'+
    '<div id="pcutPlot"></div><div id="pcutPart"></div><div id="pcutNumbers"></div>'+
    '<div id="pcutLinks"></div><figcaption>点选顶点可将它移到另一侧。固定 (u,2) 不在 S 中，S 不能为空集。加粗的边属于当前边割。</figcaption></figure>';
}
function initPortCut(id){
  const root=$("portCutPanel"),d=db.portCut,groups=[Array.from({length:2047},(_,i)=>i+1),d.minima,d.single,d.tri],
    names=["全部边割","最小边割","分离出一个顶点","分离出一个三角形"],hubs=["x","y","z","u"],
    hub=a=>Math.floor(a/3),label=a=>"("+hubs[hub(a)]+","+a%3+")",
    btn=(t,i,k,a=null)=>'<button data-pcut="'+k+'" data-i="'+i+'"'+(a===null?"":' aria-pressed="'+a+'"')+'>'+t+'</button>';
  let mode=portCutViews.get(id),mask=groups[mode][0];
  function draw(){
    const group=groups[mode],order=group.indexOf(mask),inside=i=>!!(mask&(1<<i)),
      selected=tetraPositions.map((_,i)=>i).filter(inside),
      boundary=d.edges.filter(([i,j])=>inside(i)!==inside(j)),
      local=boundary.filter(([i,j])=>hub(i)===hub(j)),
      split=hubs.filter((_,x)=>[1,2].some(i=>inside(x*3+i)!==inside(x*3)));
    $("pcutModes").innerHTML=names.map((s,i)=>btn(s,i,"mode",mode===i)).join("");
    $("pcutStep").innerHTML=btn("上一个",-1,"nav")+'<span>第 '+(order+1)+' 个，共 '+group.length+' 个</span>'+btn("下一个",1,"nav");
    $("pcutInfo").textContent="边割的大小 "+boundary.length+"　"+(d.minima.includes(mask)?"这个边割是最小边割。":"最小边割的大小为 3。");
    let svg='<svg viewBox="0 0 600 550" role="group" aria-label="图 7.26 的边割">',marked="";
    for(const [i,j] of d.edges){
      const [x,y]=tetraPositions[i],[a,b]=tetraPositions[j],
        path='<line x1="'+x+'" y1="'+y+'" x2="'+a+'" y2="'+b+'"/>';
      if(inside(i)!==inside(j))marked+=path;else svg+=path;
    }
    svg+='<g class="pcutAcross">'+marked+"</g>";
    tetraPositions.forEach(([x,y],i)=>{
      const lock=i===11||mask===(1<<i);
      svg+='<g transform="translate('+x+' '+y+')" role="button" aria-label="顶点 '+label(i)+'" aria-pressed="'+inside(i)+
        '" aria-disabled="'+lock+'" data-pcut="move" data-i="'+i+'" tabindex="0">'+
        '<rect x="-42" y="-22" width="84" height="44" rx="10"/><text y="1">'+label(i)+'</text></g>';
    });
    $("pcutPlot").innerHTML=svg+"</svg>";
    $("pcutPart").textContent="S = {"+selected.map(label).join("，")+"}";
    $("pcutNumbers").innerHTML=["被分开的三角形 "+(split.join("、")||"无"),"三角形内的边 "+local.length,"连接不同三角形的边 "+(boundary.length-local.length)].map(t=>"<span>"+t+"</span>").join("");
    $("pcutLinks").innerHTML=boundary.map(([a,b])=>'<span>'+label(a)+' – '+label(b)+'</span>').join("");
  }
  function act(b){
    if(b.getAttribute("aria-disabled")==="true")return;
    const k=b.dataset.pcut,i=+b.dataset.i,list=groups[mode];
    if(k==="mode"){mode=i;if(!groups[i].includes(mask))mask=groups[i][0]}
    if(k==="nav")mask=list[(list.indexOf(mask)+i+list.length)%list.length];
    if(k==="move"){mask^=1<<i;if(!groups[mode].includes(mask))mode=0}
    draw();root.querySelector('[data-pcut="'+k+'"][data-i="'+i+'"]')?.focus({preventScroll:true});
  }
  root.addEventListener("click",e=>{const b=e.target.closest("[data-pcut]");if(b)act(b)});
  root.addEventListener("keydown",e=>{if(e.target.matches("g[data-pcut]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}});
  draw();
}

const rotateBitsViews=new Map([
  ["ex-7.4.6",0],["eq-7.4.9",0],["def-7.4-p323-2",0],["def-7.4-p323-3",0],
  ["text-7.4-shiftbasis",0],["text-7.4-shiftindex",0],["text-7.4-shiftlaw",0],
  ["def-7.4-p324-1",1],["eq-7.4.11",1],["text-7.4-bitproduct",1],["problem-7.4.5",1]
]);
function rotateBitsPanel(){
  return '<figure class="viz" id="rotateBitsPanel"><div class="vizBar" id="rbModes"></div>'+
    '<div class="vizBar" id="rbControls"></div><div id="rbInputs"></div>'+
    '<div class="vizBar" id="rbTools"></div><div id="rbResults" aria-live="polite"></div>'+
    '<figcaption>点选数字可将 0 与 1 互换。下标按模 n 计算。</figcaption></figure>';
}
function initRotateBits(id){
  const root=$("rotateBitsPanel"),options=(len,sel,start=0)=>Array.from({length:len},(_,k)=>
    "<option"+(k+start===sel?" selected":"")+">"+(k+start)+"</option>").join(""),
    btn=(k,t,a=null)=>'<button data-rb="'+k+'"'+(a===null?"":' aria-pressed="'+a+'"')+'>'+t+'</button>',
    select=(k,s,len,sel,start=0)=>'<label>'+s+' <select id="'+k+'">'+options(len,sel,start)+'</select></label>',
    unit=()=>Array.from({length:n},(_,k)=>+(k===0)),
    act=(p,k,x)=>{const y=[];db.rotateBits[n-1][p][k].forEach((j,t)=>y[j]=x[t]);return y},
    vec=(x,k)=>'<span class="rbVec">'+x.map((v,l)=>'<button aria-label="'+k+' '+(l+1)+'" aria-pressed="'+!!v+'" data-rb="'+k+l+'">'+v+'</button>').join("")+'</span>',
    val=x=>'<span class="rbValue" data-bits="'+x.join("")+'">'+x.map(v=>'<i class="rbB'+v+'">'+v+'</i>').join("")+'</span>',
    arg=(x,k,pos)=>'<div class="rbRow"><span>'+(k==="a"?"左因子":"右因子")+'</span><span>('+vec(x,k)+', '+pos+')</span></div>';
  let mode=rotateBitsViews.get(id),n=4,i=1,j=2,a=unit(),b=unit();
  b[1]=1;
  function draw(){
    const s=(i+j)%n;
    $("rbModes").innerHTML=btn("0","比较两次作用",!mode)+btn("1","半直积乘法",!!mode);
    $("rbControls").innerHTML=select("rbN","维数 n",db.rotateBits.length,n,1)+
      (mode?select("rbI","i",n,i)+select("rbJ","j",n,j):select("rbJ","先用 j",n,j)+select("rbI","再用 i",n,i));
    $("rbInputs").innerHTML=mode?arg(a,"a",i)+arg(b,"b",j):'<div class="rbRow"><span>初始向量</span>'+vec(a,"a")+'</div>';
    $("rbTools").innerHTML=(mode?btn("inverse","将右因子改为左因子的逆元"):btn("unit","换成 e₁"))+btn("reset","恢复");
    const line=(t,x)=>'<div class="rbRow"><span>'+t+'</span>'+val(x)+'</div>';
    if(mode){
      const y=act(1,i,b),z=a.map((v,t)=>v^y[t]);
      $("rbResults").innerHTML='<div class="rbSet">'+line("右移后的向量 R<sub>"+i+"</sub>(b)",y)+
        '<div class="rbRow"><strong>乘积</strong><span id="rbPair">('+val(z)+', '+s+')</span></div>'+
        (z.every(v=>!v)&&!s?'<strong>得到单位元</strong>':"")+'</div>';
    }else{
      $("rbResults").innerHTML=["按原下标","按修正下标"].map((title,p)=>{
        const y=act(p,j,a),z=act(p,i,y),w=act(p,s,a),same=z.join("")===w.join(""),letter=p?"R":"P";
        return '<div class="rbSet"><div class="rbRow"><strong>'+title+'</strong><strong class="rbSame'+(+same)+'">'+
          (same?"结果相同":"结果不同")+'</strong></div>'+line(letter+"<sub>"+j+"</sub>(a)",y)+
          line("分两次 "+letter+"<sub>"+i+"</sub>("+letter+"<sub>"+j+"</sub>(a))",z)+
          line("直接用 "+letter+"<sub>"+s+"</sub>(a)",w)+'</div>';
      }).join("");
    }
  }
  root.addEventListener("change",e=>{
    const k=e.target.id,v=+e.target.value;
    if(k==="rbN"){n=v;i%=n;j%=n;a=unit();b=unit();if(n>1)b[1]=1}
    if(k==="rbI")i=v;if(k==="rbJ")j=v;
    draw();$(k)?.focus({preventScroll:true});
  });
  root.addEventListener("click",e=>{
    const k=e.target.closest("[data-rb]")?.dataset.rb;if(!k)return;
    if(k==="0"||k==="1")mode=+k;
    if(k==="inverse"){j=(n-i)%n;b=act(1,j,a)}
    if(k==="unit")a=unit();
    if(k==="reset"){n=4;i=1;j=2;a=unit();b=unit();b[1]=1}
    if(k[0]==="a")a[+k[1]]^=1;
    if(k[0]==="b")b[+k[1]]^=1;
    draw();root.querySelector('[data-rb="'+k+'"]')?.focus({preventScroll:true});
  });
  draw();
}

function networkDistances(adj,src){
  const d=adj.map(()=>Infinity),q=[src];d[src]=0;
  for(let k=0;k<q.length;k++)for(const y of adj[q[k]])if(!Number.isFinite(d[y])){d[y]=d[q[k]]+1;q.push(y)}
  return d;
}
const portSwapViews=new Map([
  ["thm-7.4.7",0],["text-7.4-twistedge",0],["text-7.4-twistlabels",0],["text-7.4-twistmodel",0],
  ["text-7.4-twistcube",0],["text-7.4-twistchange",1],["text-7.4-twistfour",1]
]);
function portSwapPanel(){
  return '<figure id="portSwapPanel" class="viz"><div class="vizBar" id="pswModes"></div>'+
    '<div id="pswSteps" class="vizBar"></div><div id="pswCount" class="vizBar"></div>'+
    '<div id="pswScroll"><div id="pswPlot"></div></div><div id="pswInfo" aria-live="polite"></div>'+
    '<div id="pswMoves" class="vizBar"></div><figcaption id="pswNote"></figcaption></figure>';
}
function initPortSwap(id){
  const root=$("portSwapPanel"),gray=[0,1,3,2],
    word=x=>[0,1,2,3].map(i=>(x>>i)&1).join(""),text=t=>"("+word(t>>2)+","+t%4+")",
    btn=(k,i,s,p=null)=>'<button data-psw="'+k+'" data-i="'+i+'"'+(p===null?"":' aria-pressed="'+p+'"')+'>'+s+'</button>',
    cross=([x,i])=>4*x+i,centers=Array.from({length:16},(_,x)=>[92+166*gray[(x&1)+((x>>1)&2)],92+166*gray[((x>>1)&1)+((x>>2)&2)]]),
    nodes=Array.from({length:64},(_,t)=>t),loc=nodes.map(t=>{
      const [a,b]=centers[t>>2],i=t%4,k=i%2===0?(a-92)/166:(b-92)/166,r=(k%2===0?1:-1)*(i<2?44:-44);
      return i%2===0?[a+r,b]:[a,b+r];
    });
  let mode=portSwapViews.get(id),limit=4,src=0,zoom=false;
  function draw(){
    const data=db.portSwap[mode],adj=nodes.map(t=>[(t&~3)+(t+1)%4,(t&~3)+(t+3)%4,cross(data[t>>2][t%4])]),
      dist=networkDistances(adj,src),count=d=>d.filter(l=>l<=limit).length,ca=count(networkDistances(adj,0)),cb=count(networkDistances(adj,5));
    $("pswModes").innerHTML=btn("mode",0,"按坐标编号",mode===0)+btn("mode",1,"交换两个编号",mode===1);
    $("pswSteps").innerHTML='<label>至多走 <select id="pswLimit">'+Array.from({length:9},(_,k)=>'<option'+(limit===k?" selected":"")+'>'+k+'</option>').join("")+
      '</select> 步</label>'+btn("zoom",0,zoom?"还原":"放大");
    $("pswCount").innerHTML='<span>固定两个起点</span>'+btn("sel",0,text(0)+"　"+ca,src===0)+btn("sel",5,text(5)+"　"+cb,src===5);
    let svg='<svg role="group" aria-label="Q₄ⓇC₄" viewBox="0 0 682 682">',focus="";
    for(const t of nodes)for(const v of adj[t])if(t<v){
      const [x,y]=loc[t],[u,w]=loc[v];
      let line="M"+x+" "+y;
      if(Math.abs(x-u)>400)line+=" h-26 v83 H"+(u+26)+" V"+w+" H"+u;
      else if(Math.abs(y-w)>400)line+=" v-26 h83 V"+(w+26)+" H"+u+" V"+w;
      else line+=" L"+u+" "+w;
      const chosen=t===src||v===src,reach=Math.max(dist[t],dist[v])<=limit;
      const path='<path class="'+(chosen?"pswOut":reach?"pswInside":"")+'" d="'+line+'"/>';
      if(chosen)focus+=path;else svg+=path;
    }
    svg+=focus;
    centers.forEach(([x,y],a)=>{svg+='<text class="pswWord" x="'+x+'" y="'+y+'">'+word(a)+'</text>'});
    nodes.forEach(t=>{
      const [x,y]=loc[t],l=dist[t];
      svg+='<g transform="translate('+x+' '+y+')" role="button" tabindex="0" aria-pressed="'+(src===t)+'" aria-label="'+text(t)+'，距离 '+l+
        '" data-psw="sel" data-i="'+t+'" data-d="'+l+'" class="'+(l<=limit?"pswIn":"pswFar")+'"><circle r="17"/><text y="1">'+t%4+'</text></g>';
    });
    $("pswPlot").innerHTML=svg+"</svg>";
    $("pswScroll").classList.toggle("zoom",zoom);
    $("pswInfo").innerHTML='<b>起点 '+text(src)+'　可达顶点数 '+count(dist)+'（包括起点）</b><br>'+
      (!mode?"按坐标编号时，每个起点的计数相同。":ca!==cb?"两个计数不同，不存在将一个起点映到另一个起点的自同构。":"仅比较这两个计数不能判定两点是否相似。");
    $("pswMoves").innerHTML='<span>同一副本内的邻点</span>'+adj[src].slice(0,2).map(t=>btn("sel",t,text(t))).join("")+
      '<span>其他副本中的邻点</span>'+btn("sel",adj[src][2],text(adj[src][2]));
    $("pswNote").textContent="点选圆内的编号可改变起点。每个四边形代表 C₄ 的一个副本，四位二进制串为 Q₄ 的顶点。"+(mode?"仅在 0000 处交换编号 0 和 1。":"");
  }
  function act(b){
    const k=b.dataset.psw,i=+b.dataset.i,area=b.parentNode.id;
    if(k==="mode")mode=i;if(k==="sel")src=i;if(k==="zoom")zoom=!zoom;
    draw();
    const sel='[data-psw="'+k+'"][data-i="'+i+'"]';
    const next=(area?$(area).querySelector(sel):$("pswPlot").querySelector(sel))||$("pswPlot").querySelector(sel);
    next?.focus({preventScroll:true});
    if(zoom&&area&&k!=="mode"){
      const sc=$("pswScroll"),[x,y]=loc[src];
      sc.scrollLeft=x*sc.scrollWidth/682-sc.clientWidth/2;
      sc.scrollTop=y*sc.scrollHeight/682-sc.clientHeight/2;
    }
  }
  root.addEventListener("change",e=>{if(e.target.id==="pswLimit"){limit=+e.target.value;draw();$("pswLimit").focus({preventScroll:true})}});
  root.addEventListener("click",e=>{const b=e.target.closest("[data-psw]");if(b)act(b)});
  root.addEventListener("keydown",e=>{if(e.target.matches("g[data-psw]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}});
  draw();
}

const cubeNetViews=new Map([
  ["ex-7.4.7",0],["def-7.4-p327-2",0],["text-7.4-ringcube",0],["text-7.4-cccmoves",0],
  ["text-7.4-figure727",0],["problem-7.4.7",0],["def-7.4-p327-1",1],["ex-7.4.9",1],
  ["text-7.4-highports",1],["text-7.4-sameports",1],["text-7.4-figure728",1],
  ["text-7.4-changedports",1],["text-7.4-freeports",2],["text-7.4-fourports",2],["ex-7.4.8",2]
]);
function cubeNetPanel(){
  return '<figure id="cubeNetPanel" class="viz"><div class="vizBar" id="cnnModes"></div>'+
    '<div id="cnnFacts"></div><div class="vizBar" id="cnnBar"></div>'+
    '<div id="cnnScroll"><div id="cnnPlot"></div></div><div id="cnnWhere" aria-live="polite"></div>'+
    '<div class="vizBar" id="cnnLocal"></div><div class="vizBar" id="cnnCross"></div>'+
    '<div id="cnnPath"></div><figcaption id="cnnHelp"></figcaption></figure>';
}
function initCubeNet(id){
  const options=["图 7.27　CCC₃","图 7.28　HHC₆","补上对角线　Q₄ⓇK₄"],
    btn=(op,i,s,p,dis=false)=>'<button data-cnn="'+op+'" data-v="'+i+'"'+(p==null?"":' aria-pressed="'+p+'"')+(dis?" disabled":"")+'>'+s+'</button>',
    bits=(x,n)=>x.toString(2).padStart(n,"0");
  let mode=cubeNetViews.get(id),trail=[0],zoom=false,xy,adj;
  function draw(){
    const n=mode?4:3,rows=db.cubeNet[["ccc","hhc","full"][mode]],v=trail.at(-1),g=Math.floor(v/n),i=v%n,
      word=k=>bits(k,n),digit=j=>mode?bits(j,2):String(j),
      fmt=t=>"("+word(Math.floor(t/n))+","+digit(t%n)+")",
      a=rows.flat().map(row=>row.map(([x,j])=>n*x+j)),deg=a[0].length,
      at=a[v],bridge=at[deg-1];
    adj=a;
    $("cnnModes").innerHTML=options.map((t,k)=>btn("mode",k,t,k===mode)).join("");
    $("cnnFacts").textContent="顶点数 "+a.length+"　边数 "+a.length*deg/2+"　度 "+deg;
    $("cnnBar").innerHTML=btn("undo",0,"上一步",null,trail.length===1)+btn("home",0,"回到起点",null,trail.length===1)+
      '<span>已走步数 '+(trail.length-1)+'</span>'+btn("zoom",0,zoom?"还原":"放大");
    const labels=[];
    xy=[];
    rows.forEach((row,x)=>{
      if(mode===0){
        const inner=x>=4,s=x%2?1:-1,t=x&2?1:-1,r=inner?120:211,d=inner?-86:92,
          u=354+s*r,y=354+t*r;
        xy.push([u,y],inner?[u,y+t*d]:[u+s*d,y],inner?[u+s*d,y]:[u,y+t*d]);
        labels.push([u+s*d*.311,y+t*d*.311]);
      }else{
        const u=108+164*(3-(x&1)-((x>>1)&2)),y=108+164*(((x>>2)&2)+((x>>1)&1)),
          s=(x&1)?53:-53,t=(x&2)?-53:53;
        xy.push([u+s,y],[u,y+t],[u,y-t],[u-s,y]);labels.push([u,y]);
      }
    });
    let svg='<svg role="group" aria-label="'+options[mode]+'" viewBox="0 0 708 708">',focus="";
    a.forEach((ar,p)=>ar.forEach(q=>{
      if(q<=p)return;
      const [x,y]=xy[p],[u,w]=xy[q],outer=Math.floor(p/n)!==Math.floor(q/n),sel=v===p||v===q;
      let d="M"+x+" "+y;
      if(mode&&outer&&p%4===2){
        const dy=labels[Math.floor(p/n)][1]<y?40:-40;
        d+=" C"+x+" "+(y+dy)+" "+u+" "+(w+dy)+" "+u+" "+w;
      }else if(mode&&outer&&p%4===3){
        const dx=labels[Math.floor(p/n)][0]<x?40:-40;
        d+=" C"+(x+dx)+" "+y+" "+(u+dx)+" "+w+" "+u+" "+w;
      }else d+=" L"+u+" "+w;
      const path='<path data-edge="'+p+'-'+q+'" class="'+(outer?"cnnBridge":"cnnEdge")+(sel?" cnnHot":"")+'" d="'+d+'"/>';
      if(sel)focus+=path;else svg+=path;
    }));
    svg+=focus;
    labels.forEach(([x,y],k)=>{
      const off=mode===2?44:0;
      svg+='<text class="cnnWord'+(k===g?" cnnHere":"")+'" x="'+(x+off)+'" y="'+(y+off)+'">'+word(k)+'</text>';
    });
    xy.forEach(([x,y],p)=>{
      const c=p===v?"cnnAt":p===bridge?"cnnOut":at.includes(p)?"cnnIn":"";
      svg+='<g class="'+c+'" role="button" aria-label="'+fmt(p)+'" aria-pressed="'+(v===p)+'" data-cnn="vertex" data-v="'+p+'" tabindex="0" transform="translate('+x+' '+y+')"><circle r="20"/><text y="1">'+digit(p%n)+'</text></g>';
    });
    $("cnnPlot").innerHTML=svg+"</svg>";
    $("cnnScroll").classList.toggle("zoom",zoom);
    $("cnnWhere").innerHTML='<b>当前顶点 '+fmt(v)+'</b>';
    $("cnnLocal").innerHTML="<span>同一副本内</span>"+at.slice(0,-1).map(p=>btn("go",p,fmt(p))).join("");
    $("cnnCross").innerHTML='<span>换到另一副本</span>'+btn("go",bridge,fmt(bridge))+
      '<span>翻转从'+(mode?"右":"左")+'数第 '+(i+1)+' 位</span>';
    $("cnnPath").textContent=trail.length===1?"":"走过的顶点　"+(trail.length>7?"… → ":"")+trail.slice(-7).map(fmt).join(" → ")+(trail.length>7?"　只列出最后 6 步。":"");
    $("cnnHelp").textContent="先选一个顶点，再点选邻点或下方的按钮，沿一条边走一步。点选其他顶点可另选起点。粗线标出当前顶点的关联边。"+
      (mode?"编号 00、01、10、11 从右向左依次对应四位二进制串的各位。":"圈上的编号 0、1、2 从左向右依次对应三位二进制串的各位。");
  }
  function act(b){
    const k=b.dataset.cnn,p=+b.dataset.v,bar=b.parentNode.id;
    if(k==="mode"){if(!mode||!p)trail=[0];else trail=[trail.at(-1)];mode=p}
    if(k==="undo"&&trail.length>1)trail.pop();
    if(k==="home")trail=[trail[0]];
    if(k==="zoom")zoom=!zoom;
    if(k==="vertex"||k==="go"){
      if(adj[trail.at(-1)].includes(p))trail.push(p);
      else trail=[p];
    }
    draw();
    const v=trail.at(-1),elem=bar?$(bar).querySelector('[data-cnn="'+k+'"][data-v="'+p+'"]:not(:disabled)'):null;
    (elem||$("cnnPlot").querySelector('[data-v="'+v+'"]')).focus({preventScroll:true});
    if(zoom){
      const sc=$("cnnScroll"),[x,y]=xy[v];
      sc.scrollLeft=x*sc.scrollWidth/708-sc.clientWidth/2;
      sc.scrollTop=y*sc.scrollHeight/708-sc.clientHeight/2;
    }
  }
  const root=$("cubeNetPanel");
  root.addEventListener("click",e=>{const b=e.target.closest("[data-cnn]");if(b)act(b)});
  root.addEventListener("keydown",e=>{if(e.target.matches("g[data-cnn]")&&["Enter"," "].includes(e.key)){e.preventDefault();act(e.target)}});
  draw();
}

const cliqueNetViews=new Map([
  ["problem-7.4.7",6],["text-7.4-cliquepower",6],["text-7.4-cliquedarts",5],
  ["text-7.4-cliquesix",6],["text-7.4-cliquetrans",6],["text-7.4-cliquelines",5],
  ["text-7.4-cliquesharp",4],["text-7.4-cliqueaffine",4],["text-7.4-cliqueexchange",5],
  ["text-7.4-cliqueimage",8],["text-7.4-cliquetable",9]
]);
function cliqueNetPanel(){
  return '<figure id="cliqueNetPanel" class="viz"><strong>习题 7.4.7(d)　两个完全图的替代乘积</strong>'+
    '<div class="vizBar"><label for="cqOrder">原图的阶 q</label><select id="cqOrder"></select>'+
    '<button id="cqSwap">交换起点和目标</button><button id="cqHome">恢复</button></div>'+
    '<div id="cqFacts"></div><div id="cqBoards"></div>'+
    '<div id="cqLegend"><span>同一副本中的邻点</span>　<em>反序点对</em></div>'+
    '<figcaption>行号和列号分别是点对的第一、第二坐标。点选任一非对角格，可改变起点或目标。每一行的全部顶点构成完全图。</figcaption>'+
    '<div id="cqMap" aria-live="polite"></div><div id="cqImages"></div>'+
    '<figcaption id="cqEnd"></figcaption></figure>';
}
function initCliqueNet(id){
  const {orders,actions}=db.cliqueNet, tables=new Map(actions),supported=new Map(orders),
    fmt=(x,y)=>"("+x+","+y+")",swap=(x,y,z)=>z===x?y:z===y?x:z;
  let q=cliqueNetViews.get(id), p,t;
  $("cqOrder").innerHTML=orders.map(([k])=>'<option>'+k+'</option>').join("");
  function reset(){
    $("cqOrder").value=q;
    p=[0,1];t=q>=4?[2,3]:[1,0];draw();
  }
  function draw(){
    const [x,y]=p,[u,v]=t,aff=supported.get(q),a=Array.from({length:q},(_,i)=>i),
      n=q-1,N=q*n,pi=aff?tables.get(q).flat().find(r=>r[x]===u&&r[y]===v):
        a.map(z=>swap(swap(x,u,y),v,swap(x,u,z)));
    $("cqFacts").innerHTML='K<sub>'+q+'</sub>ⓇK<sub>'+n+'</sub>　顶点数 '+N+'　边数 '+N*n/2+'　度 '+n+
      '<br><strong>'+(aff?"是 Cayley 图":"不是 Cayley 图")+'</strong>';
    $("cqBoards").style.setProperty("--cq-size",(q+1)*29+"px");
    $("cqBoards").innerHTML=[p,t].map(([b,c],h)=>{
      const label=(h?"目标":"起点")+" "+fmt(b,c);
      return '<section><b>'+label+'</b><div class="cqScroll"><div class="cqGrid" role="group" aria-label="'+label+
        '" style="grid-template-columns:repeat('+(q+1)+',1fr)"><span></span>'+a.map(i=>'<span>'+i+'</span>').join("")+
        a.map(i=>'<span>'+i+'</span>'+a.map(j=>{
          if(i===j)return '<span class="cqVoid"></span>';
          const selected=i===b&&j===c, cls=i===b&&!selected?"cqRow":i===c&&j===b?"cqOther":"";
          return '<button data-cq="'+h+'-'+i+'-'+j+'" class="'+cls+'" title="'+fmt(i,j)+
            '" aria-label="'+(h?"选取目标 ":"选取起点 ")+fmt(i,j)+'" aria-pressed="'+selected+'">'+
            (selected?"●":cls==="cqOther"?"◆":cls?"○":"·")+'</button>';
        }).join("")).join("")+'</div></div></section>';
    }).join("");
    const table=(head,vals)=>'<div class="cqScroll"><table><tbody>'+vals.map((row,j)=>'<tr><th scope="row">'+head[j]+
      '</th>'+row.map(k=>'<td>'+k+'</td>').join("")+'</tr>').join("")+'</tbody></table></div>';
    $("cqMap").innerHTML='<b>'+(aff?"将起点映到目标的唯一仿射变换":"由两次互换得到的置换")+'</b>'+
      table(["元素","像"],[a,pi]);
    const neighbors=[[x,y],...a.filter(i=>i!==x&&i!==y).map(i=>[x,i]),[y,x]];
    $("cqImages").innerHTML=table(["起点及邻点","像"],[neighbors.map(([i,j])=>fmt(i,j)),neighbors.map(([i,j])=>fmt(pi[i],pi[j]))]);
    $("cqEnd").textContent=aff?"域元素用数字编号，0 和 1 分别为加法和乘法的单位元。将两个坐标分别换为它们的像。":
      "该阶数不是素数幂。对每对起点和目标均可找到置换，但点群中没有在全部有序相异点对上正则作用的子群。";
  }
  $("cqOrder").onchange=e=>{q=+e.target.value;reset();};
  $("cqSwap").onclick=()=>{[p,t]=[t,p];draw();};
  $("cqHome").onclick=()=>{q=cliqueNetViews.get(id);reset();};
  $("cqBoards").onclick=e=>{
    const key=e.target.closest("button")?.dataset.cq;
    if(!key)return;
    const [h,b,c]=key.split("-").map(Number);
    if(h)t=[b,c];else p=[b,c];
    draw();
    $("cqBoards").querySelector('[data-cq="'+key+'"]').focus();
  };
  reset();
}

const lexNetViews=new Map([
  ["def-7.4-p328-1",0],["problem-7.4.8",1],["text-7.4-lexincidence",0],
  ["text-7.4-lexinclude",1],["text-7.4-lexcount",0],
  ["text-7.4-lexcomplete",0],["text-7.4-lexentries",1]
]);
function lexNetPanel(){
  return '<figure id="lexNetPanel" class="viz"><strong>习题 7.4.8　K₄ 与 C₃</strong>'+
    '<div class="vizBar" id="lxModes"><button>字典乘积</button><button>替代乘积</button>'+
    '<button id="lxTurn">交换两点的次序</button><button id="lxReset">恢复</button></div>'+
    '<div id="lxStats"></div><div id="lxPair"><div id="lxPlot"></div><div id="lxTable"></div></div>'+
    '<div id="lxLegend"><span>同一副本内的边</span>　<b>保留的连接边</b>　<i>删去的连接边</i></div>'+
    '<div id="lxResult" aria-live="polite"></div><figcaption>图中只画出与当前顶点关联的边。点选图中的一个顶点，查看它的邻点。'+
    '点选表格中的一格，查看相应的一对顶点。行和列依次按 x、y、z、u 分组，每组内编号为 0、1、2。</figcaption></figure>';
}
function initLexNet(id){
  const names=["x","y","z","u"],ids=Array.from({length:12},(_,i)=>i),
    label=i=>names[Math.floor(i/3)]+(i%3), pair=i=>"("+names[Math.floor(i/3)]+","+i%3+")",
    rows=db.lexNet,modes=$("lxModes").children,xy=i=>{
      const a=Math.PI*((Math.floor(i/3)-1)/2+(i%3-1)*.14);
      return [180+148*Math.cos(a),180+148*Math.sin(a)];
    },symbols=["","●","◆","○"];
  let mode,p,t;
  function reset(){mode=lexNetViews.get(id);p=0;t=3;draw();}
  function draw(){
    const keep=k=>k>0&&(k!==3||!mode),near=ids.filter(i=>keep(rows[p][i])),[x,y]=xy(p);
    for(let i=0;i<2;i++)modes[i].setAttribute("aria-pressed",String(i===mode));
    $("lxStats").textContent="边数 "+rows.flat().filter(keep).length/2+"　当前顶点 "+pair(p)+"　度 "+near.length;
    $("lxPlot").innerHTML='<svg viewBox="0 0 360 360">'+near.map(i=>{
      const [u,v]=xy(i);
      return '<line class="lx'+rows[p][i]+(t===i?' lxThick':'')+'" x1="'+x+'" y1="'+y+'" x2="'+u+'" y2="'+v+'"/>';
    }).join("")+ids.map(i=>{
      const [u,v]=xy(i);
      return '<g role="button" tabindex="0" data-lx="'+i+'" aria-label="'+pair(i)+'" aria-pressed="'+(i===p)+
        '" class="'+(i===p?'lxHere':near.includes(i)?'lx'+rows[p][i]:'')+'" transform="translate('+u+' '+v+')">'+
        (i===t?'<circle class="lxTarget" r="27"/>':'')+'<circle r="21"/><text y="1">'+label(i)+'</text></g>';
    }).join("")+'</svg>';
    $("lxTable").innerHTML='<div class="lxGrid"><span></span>'+ids.map(i=>'<span>'+label(i)+'</span>').join("")+
      rows.map((r,i)=>'<span>'+label(i)+'</span>'+r.map((k,j)=>'<button data-lxt="'+i+'-'+j+
        '" class="lx'+k+(mode&&k===3?' lxGone':'')+'" aria-pressed="'+(i===p&&j===t)+'" title="'+pair(i)+' '+pair(j)+
        '" aria-label="'+pair(i)+' '+pair(j)+'">'+symbols[k]+'</button>').join("")).join("")+'</div>';
    const k=rows[p][t];
    $("lxResult").textContent=pair(p)+"　"+pair(t)+"　"+(k===0?"两点相同":k===3?"仅在字典乘积中相邻":"在两种乘积中都相邻");
  }
  for(let i=0;i<2;i++)modes[i].onclick=()=>{mode=i;draw();};
  $("lxReset").onclick=reset;
  $("lxTurn").onclick=()=>{[p,t]=[t,p];draw();};
  $("lxTable").onclick=e=>{
    const key=e.target.closest("button")?.dataset.lxt;
    if(!key)return;
    [p,t]=key.split("-").map(Number);draw();
    $("lxTable").querySelector('[data-lxt="'+key+'"]').focus({preventScroll:true});
  };
  const choose=e=>{
    const k=e.target.closest("[data-lx]")?.dataset.lx;
    if(k==null)return;
    p=+k;t=rows[p].indexOf(2);draw();
    $("lxPlot").querySelector('[data-lx="'+k+'"]').focus({preventScroll:true});
  };
  $("lxPlot").onclick=choose;
  $("lxPlot").onkeydown=e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();choose(e);}};
  reset();
}

const distNetViews=new Map([
  ["def-7.4-p329-1",0],["def-7.4-p329-2",0],["text-7.4-distpoint",0],
  ["text-7.4-distregular",0],["text-7.4-distlayers",0],["text-7.4-distdegree",0],
  ["text-7.4-distcommon",0],["text-7.4-distshrikhande",0],
  ["text-7.4-distfailure",0],["text-7.4-distrook",1],["text-7.4-disttables",0]
]);
function distNetPanel(){
  return '<figure id="distNetPanel" class="viz"><div class="vizBar" id="dnBar">'+
    '<button>选取 x</button><button>选取 y</button><button>交换 x、y</button>'+
    '<button>第一对</button><button>第二对</button></div>'+
    '<div id="dnWhere" aria-live="polite"></div><div id="dnGrids"></div>'+
    '<div id="dnScale">到 x 的距离　<b class="dn0">0</b>　<b class="dn1">1</b>　<b class="dn2">2</b></div>'+
    '<figcaption>点选格子可改变所选顶点。每个格子的两位数字分别表示行号和列号。圆圈标出 y 的邻点，按到 x 的距离分别着色。</figcaption></figure>';
}
function initDistNet(id){
  const controls=$("dnBar").children, start=distNetViews.get(id),
    label=i=>""+Math.floor(i/4)+i%4, all=Array.from({length:16},(_,i)=>i);
  let x=0,y=10,pick=1;
  function draw(){
    for(let i=0;i<2;i++)controls[i].setAttribute("aria-pressed",String(i===pick));
    $("dnWhere").textContent="x = "+label(x)+"　y = "+label(y);
    $("dnGrids").innerHTML=[start,1-start].map(g=>{
      const d=db.distNet[g],n=all.filter(i=>d[y][i]===1),c=n.filter(i=>d[x][i]===1),
        count=j=>n.filter(i=>d[x][i]===j).length,dist=d[x][y],title=g?"车图":"Shrikhande 图";
      return '<section data-dng="'+g+'"><b>'+title+'</b>　距离 '+dist+
        '<div class="dnGrid">'+all.map(i=>{
          const tag=x===i?y===i?"x, y":"x":y===i?"y":"";
          return '<button data-dn="'+i+'" class="'+(n.includes(i)?"dnNear dn"+d[x][i]:"")+
            (tag?' dnChosen':'')+'" aria-label="'+title+'　顶点 '+label(i)+'　到 x 的距离 '+d[x][i]+
            (n.includes(i)?'　y 的邻点':'')+'"><span>'+label(i)+'</span><small>'+tag+'</small></button>';
        }).join("")+'</div><div class="dnNumbers">'+
        (dist?'c<sub>'+dist+'</sub> = '+count(dist-1)+'　':'')+
        'a<sub>'+dist+'</sub> = '+count(dist)+'　b<sub>'+dist+'</sub> = '+count(dist+1)+'</div>'+
        '<div class="dnCommon">公共邻点　'+c.map(label).join("、")+'</div>'+
        '<div class="dnMeet">'+(x===y?"两点相同":d[c[0]][c[1]]===1?"公共邻点之间有边":"公共邻点之间没有边")+'</div>'+
        '<div class="dnType">距离正则　是<br>距离可迁　'+(g?"是":"否")+'</div></section>';
    }).join("");
  }
  controls[0].onclick=()=>{pick=0;draw();};
  controls[1].onclick=()=>{pick=1;draw();};
  controls[2].onclick=()=>{[x,y]=[y,x];draw();};
  controls[3].onclick=()=>{x=0;y=10;pick=1;draw();};
  controls[4].onclick=()=>{x=0;y=6;pick=1;draw();};
  $("dnGrids").onclick=e=>{
    const el=e.target.closest("[data-dn]");
    if(!el)return;
    const i=+el.dataset.dn,g=el.closest("section").dataset.dng;
    if(pick)y=i;else x=i;
    draw();
    $("dnGrids").querySelector('[data-dng="'+g+'"] [data-dn="'+i+'"]').focus({preventScroll:true});
  };
  draw();
}

const polyaViews=new Map(["polya","weighted","fixedpaint","graphink","graphedges","fourpairs","fourclasses"]
  .map(key=>["text-7.4-"+key,1]));
function polyaPanel(){
  return '<figure class="viz" id="polyaPanel"><div id="pyTop" class="vizBar">'+
    '<b>四阶简单图</b><label>顶点置换　<select id="pyPick"></select></label>'+
    '<button>上一个</button><button>下一个</button></div>'+
    '<div id="pyKey"></div><div id="pyCycles" class="vizBar"></div>'+
    '<div id="pyGraphs"></div><div class="vizBar" id="pyBottom">'+
    '<button>上一张</button><span id="pyPos" aria-live="polite"></span><button>下一张</button></div>'+
    '<div id="pySum"></div><figcaption>选取一个轮换，将其中的点对全部连边或全部去边。'+
    '每个点对用两个顶点的编号表示。不动点也算一个轮换。</figcaption></figure>';
}
function initPolya(){
  const {rows,ends}=db.polya, pick=$("pyPick"), bar=$("pyCycles"),
    top=$("pyTop").querySelectorAll("button"), bottom=$("pyBottom").querySelectorAll("button"),
    pts=[[30,28],[158,28],[158,156],[30,156]],
    ink=["#26776c","#8b5caa","#b44728","#376db6","#996313","#bd407d"];
  let i=1,mask=5,orbits,active;
  pick.innerHTML=rows.map((r,j)=>'<option value="'+j+'">'+(j+1)+'　'+r.permutation.join(" ")+'</option>').join("");
  function update(){
    const r=rows[i], selected=ends.map((_,e)=>e).filter(e=>mask&(1<<active.indexOf(r.roots[e])));
    [...bar.children].forEach((b,j)=>b.setAttribute("aria-pressed",String(!!(mask&(1<<j)))));
    $("pyPos").textContent="第 "+(mask+1)+" 张，共 "+r.fixed+" 张";
    $("pyGraphs").innerHTML=["顶点置换前","顶点置换后"].map((title,k)=>{
      const f=v=>k?r.permutation[v]:v;
      return '<section><div>'+title+'</div><svg viewBox="0 0 188 184" role="img" aria-label="'+
        title+'　'+selected.map(e=>ends[e].map(f).join("")).join("、")+'">'+selected.map(e=>{
          const [a,b]=ends[e].map(v=>pts[f(v)]);
          return '<path d="M'+a+' L'+b+'" stroke="'+ink[e]+'"/>';
        }).join("")+pts.map((p,v)=>'<g transform="translate('+p+')"><circle r="16"/><text y="5">'+v+
          '</text></g>').join("")+'</svg></section>';
    }).join("");
    $("pySum").innerHTML='边数　'+selected.length+'　　不变的图　2<sup>'+active.length+'</sup> = '+r.fixed+
      '<br>图的同构类数　(64 + 9 × 16 + 14 × 4) / 24 = <b>11</b>';
  }
  function draw(j){
    i=(j+rows.length)%rows.length;
    pick.value=String(i);
    const r=rows[i];
    active=[...new Set(r.roots)];
    orbits=active.map(a=>{
      const list=[a];
      for(let e=r.action[a];e!==a;e=r.action[e])list.push(e);
      return list;
    });
    mask%=r.fixed;
    $("pyKey").textContent="0 1 2 3　→　"+r.permutation.join(" ")+"　　轮换数　"+active.length;
    bar.innerHTML=orbits.map((es,j)=>'<button data-py="'+j+'">('+es.map(e=>ends[e].join("")).join(" ")+')</button>').join("");
    update();
  }
  pick.onchange=()=>draw(+pick.value);
  top[0].onclick=()=>draw(i-1);
  top[1].onclick=()=>draw(i+1);
  bar.onclick=event=>{
    const b=event.target.closest("[data-py]");
    if(b){mask^=1<<Number(b.dataset.py);update();}
  };
  bottom.forEach((b,j)=>b.onclick=()=>{
    mask=(mask+(j?1:-1)+rows[i].fixed)%rows[i].fixed;
    update();
  });
  draw(i);
}

const hsNetViews=new Map([
  ["graph",0],["design",1],["triple",1],["actions",2],["orbit",2],["upper",2],
  ["limit",2],["even",2],["reach",2],["lower",2],["rank",0],["metric",0],
  ["normal",0],["free",2],["order",2],["group",2]
].map(([key,t])=>["text-7.4-hs"+key,t]));
function hsNetPanel(){
  return '<figure class="viz" id="hsNetPanel"><div class="vizBar" id="hsModes">'+
    '<b>Higman–Sims 图</b><button>公共邻点</button><button>六元集</button><button>自同构</button></div>'+
    '<div id="hsPairs"><div class="vizBar" id="hsPick"><button>选择 x</button><button>选择 y</button>'+
    '<button>交换</button><button>相邻的例子</button><button>不相邻的例子</button></div>'+
    '<div id="hsGen"><div class="vizBar"><label>自同构　<select id="hsIndex"></select></label>'+
    '<button>退一步</button><button>重复作用</button><button>回到起点</button></div>'+
    '<div id="hsParity"></div></div><div id="hsWork"><div id="hs100"></div><div id="hsStats">'+
    '<strong id="hsXY" aria-live="polite"></strong><div id="hsCount"></div><div id="hsCommon"></div>'+
    '<div id="hsLegend"><span class="hsX">x 的邻点</span><span class="hsY">y 的邻点</span>'+
    '<span class="hsBoth">公共邻点</span></div><div id="hsImages"></div></div></div></div>'+
    '<div id="hsDesign"><div class="vizBar"><button>清空</button><button>恢复</button></div>'+
    '<div id="hs22"></div><div id="hsChosen" aria-live="polite"></div><div id="hsBlocks"></div></div>'+
    '<figcaption id="hsCaption"></figcaption></figure>';
}
function initHsNet(id){
  const {adj,actions}=db.hsNet, modes=$("hsModes").querySelectorAll("button"),
    pick=$("hsPick").children, ctrl=$("hsGen").querySelectorAll("button"),
    base=$("hsIndex"), verts=adj.map((_,i)=>i), labels=["₀","₁","₂","₃","₄","₅","₆","₇","₈","₉"],
    blocks=adj.slice(23).map((r,i)=>({v:i+23,pts:r.filter(t=>t>0&&t<=22)}));
  let mode=hsNetViews.get(id),which=1,x=0,y=23,pair=[0,23],selected=[1,2,3];
  const mk=v=>'<button data-hsv="'+v+'">'+v+'</button>';
  $("hs100").innerHTML=verts.map(mk).join("");
  $("hs22").innerHTML=verts.slice(1,23).map(mk).join("");
  base.innerHTML=labels.map((s,i)=>'<option value="'+i+'">g'+s+'</option>').join("");
  const mark=(els,n)=>[...els].forEach((b,i)=>b.setAttribute("aria-pressed",String(i===n)));
  function draw(){
    const design=mode===1,action=mode===2;
    mark(modes,mode);
    $("hsPairs").hidden=design;
    $("hsDesign").hidden=!design;
    $("hsGen").hidden=!action;
    $("hsImages").hidden=!action;
    if(design){
      const out=blocks.filter(b=>selected.every(v=>b.pts.includes(v)));
      [...$("hs22").children].forEach((b,j)=>{
        b.setAttribute("aria-pressed",String(selected.includes(j+1)));
        b.className=out.length===1&&out[0].pts.includes(j+1)?"hsPart":"";
      });
      $("hsChosen").textContent="已选的点　"+(selected.join("、")||"∅")+"　　包含它们的六元集　"+out.length;
      $("hsBlocks").innerHTML=out.map(b=>'<button data-hsb="'+b.v+'"><b>'+b.v+'</b>　{'+
        b.pts.map(t=>selected.includes(t)?'<strong>'+t+'</strong>':t).join(", ")+'}</button>').join("");
      $("hsCaption").textContent="从 1 至 22 中选取三个不同的点。点选数字可选取或取消。选满三个后再选，将替换最早选取的点。";
      return;
    }
    mark([pick[0],pick[1]],which);
    const common=adj[x].filter(t=>adj[y].includes(t));
    [...$("hs100").children].forEach((b,j)=>{
      const tag=common.includes(j)?"hsBoth":adj[x].includes(j)?"hsX":adj[y].includes(j)?"hsY":"";
      const choice=x===j?(y===j?"x, y":"x"):y===j?"y":"";
      b.className=tag+(choice?" hsActive":"");
      b.setAttribute("aria-label","顶点 "+j+(choice?"　"+choice:"")+
        (tag==="hsBoth"?"　公共邻点":tag==="hsX"?"　x 的邻点":tag==="hsY"?"　y 的邻点":""));
    });
    $("hsXY").textContent="x = "+x+"　y = "+y+"　"+(x===y?"同一顶点":adj[x].includes(y)?"相邻":"不相邻");
    $("hsCount").textContent="度　"+adj[x].length+"　　公共邻点数　"+common.length;
    $("hsCommon").textContent=common.length?"{"+common.join(", ")+"}":"∅";
    if(action){
      const {images:f,order}=actions[+base.value],c=[x];
      for(let j=f[x];j!==x;j=f[j])c.push(j);
      $("hsParity").textContent="置换的阶　"+order+"　　不动点数　"+verts.filter(t=>f[t]===t).length+
        "　　"+(+base.value===9?"奇置换":"偶置换");
      $("hsImages").innerHTML='<b>像　('+f[x]+', '+f[y]+')</b><br>公共邻点　'+
        (common.length?'{'+common.map(t=>f[t]).sort((a,b)=>a-b).join(", ")+'}':'∅')+
        '<br>从 x 出发的轮换　('+c.join(" ")+')';
    }
    $("hsCaption").textContent="点选一个顶点，可更改 x 或 y。"+(action?"选取置换，比较一对顶点及其像的公共邻点。":"");
  }
  function reset(a=x,b=y){x=a;y=b;pair=[x,y];draw();}
  modes.forEach((b,i)=>b.onclick=()=>{mode=i;draw();});
  pick[0].onclick=()=>{which=0;draw();};
  pick[1].onclick=()=>{which=1;draw();};
  pick[2].onclick=()=>reset(y,x);
  pick[3].onclick=()=>reset(0,1);
  pick[4].onclick=()=>reset(0,23);
  base.onchange=()=>reset();
  $("hs100").onclick=e=>{
    const b=e.target.closest("[data-hsv]");
    if(b){const v=+b.dataset.hsv;if(which)reset(x,v);else reset(v,y);}
  };
  $("hs22").onclick=e=>{
    const b=e.target.closest("[data-hsv]");
    if(!b)return;
    const v=+b.dataset.hsv;
    selected=selected.includes(v)?selected.filter(t=>t!==v):selected.concat(v).slice(-3);
    draw();
  };
  const designBar=$("hsDesign").querySelector(".vizBar").children;
  designBar[0].onclick=()=>{selected=[];draw();};
  designBar[1].onclick=()=>{selected=[1,2,3];draw();};
  $("hsBlocks").onclick=e=>{
    const b=e.target.closest("[data-hsb]");
    if(b){mode=0;reset(0,+b.dataset.hsb);modes[0].focus();}
  };
  ctrl[0].onclick=()=>{const f=actions[+base.value].images;x=f.indexOf(x);y=f.indexOf(y);draw();};
  ctrl[1].onclick=()=>{const f=actions[+base.value].images;x=f[x];y=f[y];draw();};
  ctrl[2].onclick=()=>reset(...pair);
  draw();
}

const dsNetViews=new Map([
  ["text-1.9-max","a"],["text-1.9-figure164a","a"],["text-1.9-figure164b","b"],
  ["text-1.9-degreefive","five"],["text-1.9-hs50","seven"],["text-1.9-sharpen","a"]
]);
function dsNetPanel(){
  return '<figure class="viz" id="dsNetPanel"><div class="vizBar" id="dsCases">'+
    '<select aria-label="最大图" id="dsCase"><option value="a">图 1.64(a)</option>'+
    '<option value="b">图 1.64(b)</option><option value="pet">Petersen 图</option>'+
    '<option value="five">24 阶图</option><option value="seven">Hoffman–Singleton 图</option></select>'+
    '<button id="dsEdges">全部边</button><button id="dsZoom">放大</button></div>'+
    '<div id="dsStats"></div><div class="vizBar" id="dsTools">'+
    '<button>选取起点</button><button>选取终点</button><button>互换</button><button>取一对相距最远的顶点</button></div>'+
    '<div id="dsRoute" aria-live="polite"></div><div id="dsFigure"></div><div id="dsLayers"></div>'+
    '<figcaption>点选图中的顶点或下表中的编号，可改变起点或终点。圆内的数字是顶点编号，底色表示到起点的距离。粗线标出一条最短路。</figcaption></figure>';
}
function initDsNet(id){
  const sel=$("dsCase"),tools=$("dsTools").children,box=$("dsFigure"),layers=$("dsLayers"),
    pet=Array.from({length:10},()=>[]),cases={...db.dsNet,pet};
  for(const [u,v] of db.matching.petersen.edges){pet[u].push(v);pet[v].push(u)}
  let rows,n,diameter,far,points,start,end,pick=1,whole,zoom=false;
  function search(x){
    const queue=[x],prev=[],dist=[];
    dist[x]=0;
    for(let i=0;i<queue.length;i++){
      const v=queue[i];
      for(const y of rows[v])if(dist[y]===undefined){dist[y]=dist[v]+1;prev[y]=v;queue.push(y)}
    }
    return {dist,prev};
  }
  function place(){
    const ring=(i,r,step=0,cx=300,cy=301)=>[cx+r*Math.sin((i+step)*Math.PI*2/5),cy-r*Math.cos((i+step)*Math.PI*2/5)];
    if(n===24)return [[440,231],[187,101],[290,456],[529,302],[170,213],[184,498],
      [70,253],[120,127],[411,306],[540,231],[239,393],[456,124],[375,523],[240,543],
      [250,201],[268,273],[518,162],[455,407],[315,112],[293,342],[71,180],[340,286],[310,558],[130,381]];
    return rows.map((_,i)=>{
      if(n===50)return ring(i%5,47,0,i<25?82:478,72+129*(Math.floor(i/5)%5));
      if(i<5)return ring(i,268);
      if(n===10)return ring(i,129);
      if(n===15)return ring(i,i<10?152:84,-.5);
      if(i<10)return ring(i,202);
      return ring(Math.floor((i-9)/2),i%2?82:143);
    });
  }
  function edge(i,j){
    if(n===50&&i<25&&j>=25){
      const from=points[i],to=points[j],delta=(j-i)%5;
      return "M"+from+" C "+(172+delta*4)+","+(from[1]+(i%5===0?-39:i%5>=2&&i%5<=3?9:0))+" "+
        (388-delta*4)+","+(to[1]+(j%5===0?-39:j%5>=2&&j%5<=3?9:0))+" "+to;
    }
    const bends=n===15?{"0,8":"C 525 208 560 490 ","1,5":"Q 383 76 ","4,6":"Q 217 76 "}:{};
    return "M"+points[i]+" "+(bends[i+","+j]||"L")+points[j];
  }
  function draw(){
    const {dist,prev}=search(start),route=[end],onRoute=new Set(),names=["起点","终点"];
    while(route[0]!==start){
      const b=route[0],a=prev[b];route.unshift(a);onRoute.add(Math.min(a,b)+","+Math.max(a,b));
    }
    $("dsEdges").setAttribute("aria-pressed",String(whole));
    $("dsEdges").title=whole?"只看与起点关联的边和所选的路":"全部边";
    $("dsZoom").textContent=zoom?"还原":"放大";box.classList.toggle("dsWide",zoom);
    tools[0].setAttribute("aria-pressed",String(pick===0));tools[1].setAttribute("aria-pressed",String(pick===1));
    $("dsRoute").innerHTML='<b>起点 '+start+'　终点 '+end+'　距离 '+dist[end]+'</b><div>'+
      (start===end?'两点重合，路长为 0。':'最短路　'+route.join(' → '))+'</div>';
    const edges=["","",""],r=n===50?17:n===20?20:22;
    rows.forEach((adj,i)=>adj.forEach(j=>{
      if(j<=i)return;
      const type=onRoute.has(i+","+j)?2:i===start||j===start?1:0;
      if(type||whole)edges[type]+='<path data-dse="'+i+','+j+'" d="'+edge(i,j)+'"/>';
    }));
    const nodes=points.map(([x,y],i)=>'<g class="dsNode dsD'+dist[i]+'" transform="translate('+x+' '+y+')" data-dsv="'+i+'">'+
      '<title>'+i+'　距离 '+dist[i]+'</title>'+(start===i||end===i?'<circle class="dsRing" r="'+(r+5)+'"/>':'')+
      '<circle r="'+r+'"/><text y="1" text-anchor="middle" dominant-baseline="middle">'+i+'</text></g>').join("");
    box.innerHTML='<svg viewBox="'+(n===50?'0 0 560 662':n===24?'0 0 600 600':'0 0 600 555')+
      '" aria-label="'+sel.selectedOptions[0].text+'">'+edges.map((g,i)=>'<g class="dsEdge'+i+'">'+g+'</g>').join("")+nodes+'</svg>';
    layers.innerHTML=Array.from({length:diameter+1},(_,d)=>'<div class="dsD'+d+'"><b>距离 '+d+'</b><div>'+
      rows.map((_,i)=>dist[i]===d?'<button data-dsv="'+i+'" aria-label="'+names[pick]+' '+i+'" aria-pressed="'+
        ([start,end][pick]===i)+'">'+i+'</button>':"").join("")+'</div></div>').join("");
  }
  function reset(){
    rows=cases[sel.value];n=rows.length;whole=n!==50;zoom=false;pick=1;
    diameter=0;points=place();
    rows.forEach((_,x)=>search(x).dist.forEach((d,y)=>{if(d>diameter){diameter=d;far=[x,y]}}));
    [start,end]=far;
    const deg=Math.max(...rows.map(r=>r.length)),size=rows.reduce((s,a)=>s+a.length,0)/2,
      bound=1+Array.from({length:diameter},(_,i)=>deg*(deg-1)**i).reduce((a,b)=>a+b,0);
    $("dsStats").innerHTML=["顶点数 "+n,"边数 "+size,"最大度 "+deg,"直径 "+diameter,"Moore 界 "+bound].map(s=>"<span>"+s+"</span>").join("");
    draw();box.scrollTo(0,0);
  }
  function choose(e){
    const u=e.target.closest("[data-dsv]");if(!u)return;
    const val=Number(u.dataset.dsv);
    if(pick)end=val;else start=val;
    draw();
    if(e.currentTarget===layers)layers.querySelector('[data-dsv="'+val+'"]').focus({preventScroll:true});
  }
  box.onclick=layers.onclick=choose;
  tools[0].onclick=()=>{pick=0;draw()};tools[1].onclick=()=>{pick=1;draw()};
  tools[2].onclick=()=>{[start,end]=[end,start];draw()};tools[3].onclick=()=>{[start,end]=far;draw()};
  $("dsEdges").onclick=()=>{whole=!whole;draw()};
  $("dsZoom").onclick=()=>{zoom=!zoom;draw()};
  sel.value=dsNetViews.get(id);sel.onchange=reset;reset();
}

const mooreChartViews=new Map([
  ["text-1.9-unique2",2],["text-1.9-unique3",3],["text-1.9-unique7",7],
  ["text-1.9-fourpoints",3],["text-1.9-cyclecount",7],["text-1.9-splitfive",7],
  ["text-1.9-stayfive",7],["text-1.9-pairfive",7],["text-1.9-matchfive",7],
  ["text-1.9-shiftfive",7],["text-1.9-tablefive",7]
]);
function mooreRows(d){
  if(d===7)return db.dsNet.seven;
  const rows=Array.from({length:d*d+1},()=>[]);
  for(const [x,y] of db.colors[d-2].edges){rows[x].push(y);rows[y].push(x)}
  return rows.map(r=>r.sort((x,y)=>x-y));
}
function mooreRings(rows){
  const rings=[];
  function walk(path){
    const x=path[0],last=path.at(-1);
    if(path.length===5){
      if(path[1]<last&&rows[last].includes(x))rings.push(path);
      return;
    }
    for(const y of rows[last])if(y>x&&!path.includes(y))walk([...path,y]);
  }
  rows.forEach((_,x)=>walk([x]));
  return rings;
}
function mooreParts(rows,ring,normalize){
  const fringe=new Set(ring.flatMap(x=>rows[x]).filter(x=>!ring.includes(x)));
  const pieces=(side,skip)=>{
    const seen=new Set(skip),blocks=[];
    for(let x=0;x<rows.length;x++){
      if(seen.has(x)||fringe.has(x)!==side)continue;
      const group=[x];seen.add(x);
      for(const u of group)for(const v of rows[u])if(fringe.has(v)===side&&!seen.has(v)){
        seen.add(v);group.push(v);
      }
      blocks.push(group);
    }
    return blocks;
  };
  const match=(x,p)=>rows[x].find(y=>p.includes(y));
  let B=pieces(true,[]).map(p=>ring.map(x=>match(x,p)));
  let A=[ring,...pieces(false,ring).map(p=>B[0].map(z=>match(z,p)))];
  const shifts=()=>A.map(p=>B.map(q=>q.indexOf(match(p[0],q))));
  const c=shifts();
  if(normalize&&A.length===5){
    B=B.map((_,j)=>B[c[1].indexOf(j)]);
    const col=shifts().map(row=>row[1]);
    A=A.map((_,i)=>A[col.indexOf(i)]);
  }
  return {A,B,c:shifts()};
}
function mooreChartPanel(){
  return '<figure class="viz" id="mooreChartPanel"><div class="vizBar">'+
    '<select aria-label="Moore 图" id="moGraph"><option value="2">5 圈</option>'+
    '<option value="3">Petersen 图</option><option value="7">Hoffman–Singleton 图</option></select>'+
    '<button id="moPrev">前一个</button><select aria-label="所选的 5 圈" id="moRing"></select>'+
    '<button id="moNext">后一个</button></div><div id="moBase"></div>'+
    '<div id="moModes" class="vizBar"><button>按原编号</button><button>给各圈重新编号</button></div>'+
    '<div id="moWork"><div id="moTable"></div><div id="moDraw"></div></div>'+
    '<div id="moEdge" aria-live="polite"></div><div id="moLists"></div><figcaption id="moHint"></figcaption></figure>';
}
function initMooreChart(id){
  const sel=$("moGraph"),ring=$("moRing"),modes=$("moModes"),panel=$("mooreChartPanel"),
    table=$("moTable"),drawing=$("moDraw"),lists=$("moLists");
  let d=mooreChartViews.get(id),rows,rings,at=0,normal=!["text-1.9-matchfive","text-1.9-shiftfive"].includes(id),
    i=0,j=0,x=0,part;
  const idx=k=>"₀₁₂₃₄"[k],five=[0,1,2,3,4];
  function show(){
    const {A,B,c}=part,r=A[i],s=B[j],delta=s?c[i][j]:0,y=(x+delta)%5;
    const label=(a,k)=>a+idx(k);
    $("moBase").textContent=d===2?"该图只有一个 5 圈。":"所选的 5 圈　"+rings[at].join(" → ")+" → "+rings[at][0];
    if(d===7){
      for(let t=0;t<2;t++)modes.children[t].setAttribute("aria-pressed",String(t===+normal));
      table.innerHTML='<b>移位表　'+(normal?'cᵢⱼ = ij':'cᵢⱼ')+'</b><div id="moGrid"><span></span>'+
        five.map(v=>'<span>B'+idx(v)+'</span>').join('')+c.map((row,u)=>'<span>A'+idx(u)+'</span>'+
        row.map((t,v)=>'<button data-mo-pair="'+(5*u+v)+'" aria-label="A'+idx(u)+' B'+idx(v)+
          '　编号之差 '+t+'" aria-pressed="'+(u===i&&j===v)+'">'+t+'</button>').join('')).join('')+
        '</div><small>点选表中一格，查看两个 5 圈之间的完备匹配。</small>';
    }else table.replaceChildren();
    const loc=(a,k)=>{
      const z=(k-(a?delta:0))*2*Math.PI/5,radius=a?86:169;
      return [199+radius*Math.sin(z),193-radius*Math.cos(z)];
    };
    let lines="",nodes="";
    function path(p,q,cl){lines+='<path class="'+cl+'" d="M'+p+' L'+q+'"/>'}
    function dot(a,k,n){
      const tag=a?'B'+idx(j):'A'+idx(i),chosen=k===(a?y:x);
      nodes+='<g transform="translate('+loc(a,k)+')" class="moDot mo'+a+(chosen?' moFocus':'')+'" '+
        'role="button" tabindex="0" data-mo-v="'+((a?5:0)+k)+'" aria-label="'+tag+'('+k+')　原顶点 '+n+
        '" aria-pressed="'+chosen+'"><circle r="21"/><text>'+n+'</text></g>';
    }
    for(const t of five){
      const z=(t+delta)%5;
      path(loc(0,t),loc(0,(t+1)%5),'moA');dot(0,t,r[t]);
      if(s){
        path(loc(1,z),loc(1,(z+2)%5),'moB');dot(1,z,s[z]);
        path(loc(0,t),loc(1,z),'moCross'+(t===x?' moChosen':''));
      }
    }
    drawing.innerHTML='<svg viewBox="0 0 398 359" aria-label="5 圈">'+lines+nodes+'</svg>';
    $("moEdge").innerHTML=s?'<b>匹配边　'+r[x]+' — '+s[y]+'</b>　'+label("A",i)+'('+x+') ↔ '+
      label("B",j)+'('+y+')<div>'+x+' + '+delta+' ≡ '+y+' (mod 5)</div>':'原顶点　'+r[x];
    const block=(a,vals,h)=>'<div class="moBlock mo'+a+'"><span> </span>'+
      five.map(t=>'<small>'+t+'</small>').join('')+vals.map((row,u)=>'<b>'+label(a?'B':'A',u)+'</b>'+
        row.map((n,t)=>'<button data-mo-val="'+[a,u,t].join(',')+'" title="'+label(a?'B':'A',u)+
          '('+t+')" class="'+(u===h?'moHot':'')+'" aria-pressed="'+(u===h&&t===(a?y:x))+'">'+n+'</button>').join('')).join('')+'</div>';
    lists.innerHTML='<div>圈内编号　0–4</div><div id="moAll">'+block(0,A,i)+(s?block(1,B,j):'')+'</div>';
    $("moHint").textContent=s?'实线表示 5 圈的边，虚线表示匹配边。圆内是原图的顶点编号。选择一个顶点，查看与它匹配的顶点。下标和圈内编号均从 0 开始，按模 5 计算。':'圆内是原图的顶点编号。';
  }
  function reset(){
    ring.selectedIndex=at;
    part=d===2?{A:[rings[at]],B:[],c:[]}:mooreParts(rows,rings[at],normal);
    i=j=d===7?1:0;x=0;show();
  }
  function load(){
    rows=mooreRows(d);rings=mooreRings(rows);at=0;
    sel.value=String(d);panel.dataset.degree=d;
    ring.innerHTML=rings.map((_,k)=>'<option>第 '+(k+1)+' 个，共 '+rings.length+' 个</option>').join('');
    reset();
  }
  function take(el){
    let attr;
    if(el.dataset.moPair!==undefined){
      const q=+el.dataset.moPair;i=Math.floor(q/5);j=q%5;attr="data-mo-pair";
    }else if(el.dataset.moV!==undefined){
      const t=+el.dataset.moV;x=t<5?t:(t-part.c[i][j])%5;attr="data-mo-v";
    }else{
      const [a,u,t]=el.dataset.moVal.split(",").map(Number);
      if(a){j=u;x=(5+t-part.c[i][j])%5}else{i=u;x=t}
      attr="data-mo-val";
    }
    const value=el.getAttribute(attr);
    show();panel.querySelector("["+attr+"='"+value+"']").focus({preventScroll:true});
  }
  sel.onchange=()=>{d=+sel.value;load()};
  ring.onchange=()=>{at=ring.selectedIndex;reset()};
  $("moPrev").onclick=()=>{at=(at+rings.length-1)%rings.length;reset()};
  $("moNext").onclick=()=>{at=(at+1)%rings.length;reset()};
  modes.children[0].onclick=()=>{normal=false;reset()};
  modes.children[1].onclick=()=>{normal=true;reset()};
  panel.addEventListener("click",e=>{
    const el=e.target.closest("[data-mo-v],[data-mo-val],[data-mo-pair]");
    if(el)take(el);
  });
  drawing.onkeydown=e=>{
    const el=e.target.closest("[data-mo-v]");
    if(el&&["Enter"," "].includes(e.key)){e.preventDefault();take(el)}
  };
  load();
}

const triFlowViews=new Map([
  ["text-6.4-sixedge",0],["text-6.4-nofive",1],["text-6.4-boundary",0],
  ["text-6.4-labels",0],["text-6.4-multithree",0],["text-6.4-fluxthree",0]
]);
function triFlowPanel(){
  const choice=(id,title)=>'<label>'+title+' <select id="tf'+id+'"></select></label>';
  return '<figure id="triFlowPanel" class="viz">'+
    '<div class="vizBar"><select id="tfGraph" aria-label="边连通度">'+
    '<option value="0">6 边连通</option><option value="1">4 边连通</option></select>'+
    '<select id="tfFilter" aria-label="选法"><option value="0">全部选法</option>'+
    '<option value="1">模 3 流</option><option value="2">指定余数</option></select>'+
    '<button id="tfPrev">上一组</button><span id="tfCount"></span><button id="tfNext">下一组</button></div>'+
    '<div id="tfResidues" hidden><div class="vizBar">'+choice("A","A")+choice("B","B")+
    '<span id="tfC"></span></div><small>三个余数之和模 3 为 0，第三个余数由前两个确定。</small></div>'+
    '<div id="tfWork"><div id="tfDrawing"></div><div id="tfDetails">'+
    '<div class="vizBar"><button id="tfStart">初始值</button><button id="tfLift">整数 3 流</button></div>'+
    '<div id="tfTable"></div><p id="tfExplain" aria-live="polite"></p>'+
    '<div>初始正向边数</div><div id="tfPos" class="vizBar">'+choice("AB","AB")+choice("BC","BC")+choice("CA","CA")+
    '</div></div></div><figcaption id="tfGuide"></figcaption></figure>';
}
function initTriFlow(id){
  const names=["A","B","C"], pairs=["AB","BC","CA"], modes=$("tfFilter"), graph=$("tfGraph"),
    pos=pairs.map(x=>$("tf"+x)), residues=[$("tfA"),$("tfB")],
    fmt=n=>String(n).replace("-","−"), opts=n=>Array.from({length:n},(_,i)=>'<option>'+i+'</option>').join("");
  graph.value=triFlowViews.get(id);
  modes.value=id.endsWith("boundary")?2:id.endsWith("multithree")?0:1;
  residues.forEach((e,i)=>{e.innerHTML=opts(3);e.value=i?2:1});
  let row,group,lift=false;
  function setup(){
    const g=db.triFlow[+graph.value],f=+modes.value;
    group=g.rows.filter(r=>f===0||(f===1?r.lift.length:residues.every((u,i)=>r.beta[i]===+u.value)));
    row=group[0];lift=false;
    pos.forEach((u,i)=>u.innerHTML=opts(g.sizes[i]+1));
    $("tfResidues").hidden=f!==2;
    draw();
  }
  function draw(){
    const g=db.triFlow[+graph.value],vals=lift?row.lift:row.start;
    const net=[0,0,0],out=[0,0,0],inc=[0,0,0],points=[[210,48],[363,314],[57,314]];
    let n=0,paths="",tags="";
    for(const [i,[x,y]] of points.entries()){
      const z=(i+1)%3,[u,v]=points[z],len=Math.hypot(u-x,v-y),dx=(u-x)/len,dy=(v-y)/len;
      for(let a=0;a<g.sizes[i];a++,n++){
        const w=vals[n],hot=w!==row.start[n],c=hot?"var(--warn)":w>0?"var(--accent)":"var(--tfblue)",
          t=32*(a-(g.sizes[i]-1)/2),mx=(x+u)/2,my=(y+v)/2,cx=mx+2*t*dy,cy=my-2*t*dx,
          tx=mx+t*dy,ty=my-t*dx;
        out[i]+=w;inc[z]+=w;
        const angle=Math.atan2(dy,dx)*180/Math.PI;
        paths+='<path d="M'+x+' '+y+' Q'+cx+' '+cy+' '+u+' '+v+'" stroke="'+c+'" stroke-width="'+
          (hot?4.8:2.2)+'" fill="none"/>'+
          '<path transform="translate('+tx+' '+ty+') rotate('+angle+')" fill="'+c+'" d="M32 0 L19 6 L19 -6 Z"/>';
        tags+='<g transform="translate('+tx+' '+ty+')"><rect x="-16" width="32" y="-12" height="24" rx="5" fill="var(--surface)"/>'+
          '<text fill="'+c+'" font-weight="'+(hot?800:550)+'">'+fmt(w)+'</text></g>';
      }
    }
    const dots=points.map(([x,y],i)=>{
      net[i]=out[i]-inc[i];
      return '<g transform="translate('+x+' '+y+')"><circle r="23" fill="var(--surface)" stroke="var(--ink)" stroke-width="2"/>'+
        '<text fill="var(--ink)">'+names[i]+'</text></g>';
    }).join("");
    $("tfDrawing").innerHTML='<svg viewBox="0 0 420 375" role="img" aria-label="AB、BC、CA 上的流量">'+paths+tags+dots+'</svg>';
    $("tfC").textContent="C　"+row.beta[2];
    $("tfCount").textContent="第 "+(group.indexOf(row)+1)+" 组，共 "+group.length+" 组";
    $("tfStart").setAttribute("aria-pressed",String(!lift));
    $("tfLift").setAttribute("aria-pressed",String(lift));
    $("tfLift").disabled=!row.lift.length;
    pos.forEach((e,i)=>e.value=row.pos[i]);
    const fields=[["顶点",names],["流出量",out],["流入量",inc],["净流出量",net],["模 3",row.beta]];
    $("tfTable").innerHTML='<table>'+fields.map(([s,arr],i)=>'<tr><th scope="row">'+s+'</th>'+
      arr.map(a=>i?'<td>'+fmt(a)+'</td>':'<th scope="col">'+a+'</th>').join("")+'</tr>').join("")+'</table>';
    $("tfExplain").textContent=lift?"净流出量均为 0。":row.lift.length?"净流出量都是 3 的倍数。":"所选赋值不构成模 3 流。";
    $("tfGuide").textContent="沿箭头方向取正值。"+(lift?"加粗的边是调整时流量改变的边。":
      "每组重边中先列正向的边。选择各组重边中取正值的边数，可以改变初始赋值。");
  }
  [graph,modes,...residues].forEach(e=>e.onchange=setup);
  pos.forEach(e=>e.onchange=()=>{
    modes.value="0";$("tfResidues").hidden=true;
    group=db.triFlow[+graph.value].rows;
    row=group.find(r=>pos.every((u,i)=>r.pos[i]===+u.value));lift=false;draw();
  });
  const move=d=>{row=group[(group.indexOf(row)+d+group.length)%group.length];lift=lift&&!!row.lift.length;draw()};
  $("tfPrev").onclick=()=>move(-1);
  $("tfNext").onclick=()=>move(1);
  $("tfLift").onclick=()=>{lift=true;draw()};
  $("tfStart").onclick=()=>{lift=false;draw()};
  setup();
}

const kwFlowViews=new Map([
  ["text-6.4-kochol",0],["text-6.4-kcopy",0],["text-6.4-kwidth",0],["text-6.4-kodd",1],
  ["text-6.4-kextend",1],["text-6.4-ktable",0]
]);
function kwFlowPanel(){
  return '<figure id="kwFlowPanel" class="viz">'+
    '<div class="vizBar"><select id="kwSet" aria-label="模 3 流">'+
    '<option value="0">所有全非零模 3 流</option><option value="1">只看五对重边的流量和</option></select>'+
    '<button id="kwPrev">上一组</button><span id="kwCount"></span><button id="kwNext">下一组</button></div>'+
    '<div id="kwWork"><div id="kwDrawing"></div><div id="kwInfo">'+
    '<div id="kwTable"></div><div class="vizBar" id="kwGood"></div><p aria-live="polite" id="kwWhy"></p>'+
    '</div></div><figcaption id="kwGuide"></figcaption></figure>';
}
function initKwFlow(id){
  const all=db.kwFlow,unique=[...new Map(all.map(r=>[r.sum.join(),r])).values()],
    points=Array.from({length:5},(_,i)=>{const a=2*Math.PI*i/5;
      return [210+154*Math.sin(a),210-154*Math.cos(a)]}),mode=$("kwSet");
  mode.value=kwFlowViews.get(id);
  let list=+mode.value?unique:all,at=0,v=0;
  function show(first=false){
    const r=list[at];
    if(first)v=r.ok.indexOf(true);
    $("kwCount").textContent="第 "+(at+1)+" 组，共 "+list.length+" 组";
    let edges="",marks="";
    function edge(i,j,s,curve){
      const [x,y]=points[i],[u,w]=j<0?[210,210]:points[j],dx=u-x,dy=w-y,l=Math.hypot(dx,dy),
        tx=(x+u)/2+curve*dy/l,ty=(y+w)/2-curve*dx/l,angle=Math.atan2(dy,dx)*180/Math.PI+(s===1?0:180),
        hot=i===v||j===v,col=hot?(r.ok[v]?"var(--accent)":"var(--warn)"):"var(--minor)";
      edges+='<g stroke="'+col+'" opacity="'+(hot?1:.68)+'">'+
        '<path d="M'+x+' '+y+' Q'+((x+u)/2+2*curve*dy/l)+' '+((y+w)/2-2*curve*dx/l)+' '+u+' '+w+
        '" fill="none" stroke-width="'+(hot?4:2)+'"/><polygon points="10,0 -7,-7 -7,7" transform="translate('+
        tx+' '+ty+') rotate('+angle+')" fill="'+col+'"/></g>';
    }
    points.forEach(([x,y],i)=>{
      const j=(i+1)%5,angle=(i+.5)*2*Math.PI/5;
      edge(i,j,r.pair[i][0],20);edge(i,j,r.pair[i][1],-20);edge(i,-1,r.spoke[i],0);
      marks+='<g transform="translate('+(210+182*Math.sin(angle))+' '+(210-182*Math.cos(angle))+')">'+
        '<rect x="-17" y="-15" width="34" height="30" rx="6" fill="var(--tint)"/>'+
        '<text fill="var(--ink)">'+r.sum[i]+'</text></g>';
      marks+='<g data-kw="'+i+'" transform="translate('+x+' '+y+')" style="cursor:pointer">'+
        '<circle r="22" stroke="var(--ink)" stroke-width="2" fill="'+(i===v?"var(--ink)":"var(--surface)")+'"/>'+
        '<text fill="'+(i===v?"var(--surface)":"var(--ink)")+'">'+i+'</text></g>';
    });
    $("kwDrawing").innerHTML='<svg viewBox="0 12 420 406" role="img" aria-label="五个副本与中心">'+edges+marks+
      '<circle cx="210" cy="210" r="23" fill="var(--surface)" stroke="var(--ink)" stroke-width="2"/>'+
      '<text x="210" y="210" fill="var(--ink)">z</text></svg>';
    $("kwTable").innerHTML='<table><thead><tr><th>顶点</th><th>前一对流量和</th><th>后一对流量和</th><th>mᵢ</th></tr></thead><tbody>'+
      points.map((_,i)=>'<tr tabindex="0" data-kw="'+i+'" class="'+(i===v?"kwOn":"")+'"><td>'+i+'</td><td>'+r.sum[(i+4)%5]+
        '</td><td>'+r.sum[i]+'</td><td>'+r.spoke[i]+'</td></tr>').join("")+'</tbody></table>';
    $("kwGood").innerHTML='符合条件的副本 '+r.ok.map((ok,i)=>ok?
      '<button data-kw="'+i+'" aria-pressed="'+(v===i)+'">'+i+'</button>':"").join("");
    $("kwWhy").textContent="顶点 "+v+"　"+(r.ok[v]?(r.spoke[v]===1?
      "四条边都指向这个副本，另一条边指向中心。":"四条边都从这个副本出发，另一条边来自中心。"):
      "有一对重边的流量之和为 0。");
    $("kwGuide").textContent="点选圈上的顶点，查看与它关联的五条边。箭头表示流向。外侧数字为两条重边的流量之和，顺时针为正。mᵢ 表示从顶点 i 到中心 z 的流量。各数均按模 3 计算。"+(+mode.value?"每组只画一种取值。":"");
  }
  $("kwWork").onclick=e=>{const t=e.target.closest("[data-kw]");if(!t)return;
    v=+t.dataset.kw;show();if(t.tagName==="BUTTON")$("kwGood").querySelector('[aria-pressed="true"]')?.focus({preventScroll:true})};
  $("kwTable").onkeydown=e=>{
    if(!["Enter"," "].includes(e.key))return;
    e.preventDefault();e.target.click();$("kwTable").querySelector("tr.kwOn")?.focus({preventScroll:true});
  };
  $("kwPrev").onclick=()=>{at=(at+list.length-1)%list.length;show(true)};
  $("kwNext").onclick=()=>{at=(at+1)%list.length;show(true)};
  mode.onchange=()=>{const cur=list[at];list=+mode.value?unique:all;
    at=+mode.value?unique.findIndex(r=>r.sum.join()===cur.sum.join()):all.indexOf(cur);show()};
  show(true);
}

const nineGridViews=new Map([["text-7.2-leastnine",0],["text-7.2-leastmatrix",0],["text-7.2-leastcenter",0]]);
function nineGridPanel(){
  return '<figure class="viz" id="nineGridPanel">'+
    '<div class="vizBar"><button id="ngPrev">上一格</button><button id="ngNext">下一格</button>'+
    '<button id="ngSwap">交换两部</button><button id="ngReset">恢复</button></div>'+
    '<div id="ngWork"><div id="ngTable"></div><div id="ngSide" aria-live="polite"></div></div>'+
    '<figcaption>点选表格中的一格，查看对应的两个顶点是否相邻。圆圈标出余数为 0 的格子。交换两部后，所选格子移到关于主对角线对称的位置。</figcaption></figure>';
}
function initNineGrid(){
  const box=$("ngTable"),rows=db.nineGrid,label=i=>rows[i].pair.join(""),
    key=i=>"("+rows[i].pair.join(",")+")",near=i=>rows[i].values.flatMap((v,j)=>v?[]:[j]);
  let pos=4*9+6;
  box.innerHTML='<table aria-label="两部的邻接关系"><thead><tr><th></th>'+
    rows.map((r,i)=>'<th scope="col">'+label(i)+'</th>').join("")+'</tr></thead><tbody>'+
    rows.map((r,i)=>'<tr><th scope="row">'+label(i)+'</th>'+r.values.map((v,j)=>
      '<td><button data-ng="'+(9*i+j)+'" aria-label="'+key(i)+' '+key(j)+' 余数 '+v+'">'+
      '<span class="'+(v?"":"ngZero")+'">'+v+'</span></button></td>').join("")+'</tr>').join("")+'</tbody></table>';
  const cells=Array.from(box.querySelectorAll("button"));
  function draw(next){
    pos=(next+81)%81;
    const i=Math.floor(pos/9),j=pos%9,[r,s]=rows[i].pair,[t,u]=rows[j].pair,v=rows[i].values[j];
    cells.forEach((el,k)=>{
      el.setAttribute("aria-pressed",k===pos);
      el.tabIndex=k===pos?0:-1;
      el.classList.toggle("ngCross",Math.floor(k/9)===i||k%9===j);
      el.classList.toggle("ngMirror",k===j*9+i&&k!==pos);
    });
    box.querySelectorAll("thead th").forEach((el,k)=>el.classList.toggle("ngHead",k===j+1));
    box.querySelectorAll("tbody th").forEach((el,k)=>el.classList.toggle("ngHead",k===i));
    function line(x,y,part){
      const a=near(x),idx=k=>48+102*k;
      return '<svg viewBox="0 0 300 124" role="img" aria-label="'+part+' '+key(x)+' · 邻点 '+a.map(key).join("、")+'">'+
        a.map((b,k)=>'<path d="M150 29 L'+idx(k)+' 92" stroke="'+(b===y?"var(--warn)":"var(--minor)")+
          '" stroke-width="'+(b===y?3:1.4)+'"/>').join("")+
        '<text x="58" y="31">'+part+'</text><rect x="113" y="11" width="74" height="36" rx="18" fill="var(--accent)"/>'+
        '<text x="150" y="31" fill="var(--surface)">'+key(x)+'</text>'+
        a.map((b,k)=>'<g><rect x="'+(idx(k)-36)+'" y="75" width="72" height="34" rx="17" fill="'+
          (b===y?"var(--gold)":"var(--surface)")+'" stroke="'+(b===y?"var(--warn)":"var(--border)")+
          '"/><text x="'+idx(k)+'" y="94">'+key(b)+'</text></g>').join("")+'</svg>';
    }
    $("ngSide").innerHTML=line(i,j,"第一部")+'<div id="ngValue"><b>'+key(i)+' 与 '+key(j)+(v?" 不相邻":" 相邻")+
      '</b><div>'+s+' + '+r+' × '+t+' + '+u+' ≡ '+v+' (mod 3)</div></div>'+line(j,i,"第二部");
  }
  cells.forEach((el,k)=>{
    el.onclick=()=>draw(k);
    el.onkeydown=e=>{
      const step={ArrowLeft:-1,ArrowRight:1,ArrowUp:-9,ArrowDown:9}[e.key];
      if(step){e.preventDefault();draw(k+step);cells[pos].focus();}
    };
  });
  $("ngPrev").onclick=()=>draw(pos-1);
  $("ngNext").onclick=()=>draw(pos+1);
  $("ngSwap").onclick=()=>draw(pos%9*9+Math.floor(pos/9));
  $("ngReset").onclick=()=>draw(4*9+6);
  draw(pos);
}

const quatNetViews=new Map([["text-7.2-leastquaternion",0],["text-7.2-leastinvert",0],["text-7.2-leastpower",0]]);
function quatNetPanel(){
  return '<figure class="viz" id="quatNetPanel">'+
    '<div class="vizBar"><b>四元数群</b><button id="qnPrev">前一条</button><span id="qnPos"></span>'+
      '<button id="qnNext">后一条</button><button id="qnReset">恢复</button></div>'+
    '<div id="qnPick"><section><b>左部顶点</b><div id="qnLeft"></div></section>'+
    '<section><b>右部顶点</b><div id="qnRight"></div></section></div>'+
    '<div id="qnPair" aria-live="polite"></div>'+
    '<figcaption>选择左部顶点 g，再选取右部的一个邻点。粗线标出所选的边和它在交换两部后的像。每个顶点换到另一部，编号从 g 变为 kgk⁻¹。</figcaption></figure>';
}
function initQuatNet(){
  const names=["1","i","j","k","−1","−i","−j","−k"],rows=db.quatNet,
    image=g=>rows[g].image,edge=(g,a)=>rows[g].near[a],start=5;
  let pos=start;
  function choices(id,size,onPick){
    const box=$(id);
    const buttons=Array.from({length:size},(_,k)=>{
      const b=document.createElement("button");
      b.onclick=()=>onPick(k);box.append(b);return b;
    });
    return (labels,chosen)=>buttons.forEach((b,k)=>{
      b.textContent=labels[k];b.setAttribute("aria-pressed",k===chosen);
    });
  }
  const left=choices("qnLeft",8,k=>draw(k*3+pos%3)),
    right=choices("qnRight",3,k=>draw(pos-pos%3+k));
  function diagram(g,h,after){
    const title=after?"交换两部后":"原图",y=i=>23+i*37,color=i=>i===Number(after)?"var(--accent)":"var(--warn)";
    function path(i,j,selected){
      return '<path d="M32 '+y(i)+' L228 '+y(j)+'" stroke="'+(selected?"url(#qn"+Number(after)+")":"var(--minor)")+
        '" stroke-width="'+(selected?4:1.25)+'" opacity="'+(selected?1:0.36)+'"/>';
    }
    function dot(i,k){
      const picked=i===(k?h:g),x=k?228:32;
      return '<g><circle cx="'+x+'" cy="'+y(i)+'" r="15" stroke="'+(picked?color(k):"var(--border)")+
        '" stroke-width="'+(picked?2:1)+'" fill="'+(picked?(color(k)==="var(--accent)"?"var(--tint)":"var(--gold)"):"var(--surface)")+
        '"/><text x="'+x+'" y="'+(y(i)+1)+'" fill="'+(picked?color(k):"var(--ink)")+'">'+names[i]+'</text></g>';
    }
    return '<section><b>'+title+'</b><div class="qnEdge"><strong style="color:'+color(0)+'">'+names[g]+
      '</strong> — <strong style="color:'+color(1)+'">'+names[h]+'</strong></div>'+
      '<svg viewBox="0 0 260 305" role="img" aria-label="'+title+' · 左部顶点 '+names[g]+' · 右部顶点 '+names[h]+'">'+
      '<defs><linearGradient id="qn'+Number(after)+'" gradientUnits="userSpaceOnUse" x1="32" x2="228" y1="0" y2="0">'+
        '<stop stop-color="'+color(0)+'"/><stop offset="1" stop-color="'+color(1)+'"/></linearGradient></defs>'+
      rows.map((r,i)=>r.near.map(j=>i===g&&j===h?"":path(i,j,false)).join("")).join("")+
      path(g,h,true)+rows.map((_,i)=>dot(i,0)+dot(i,1)).join("")+'</svg></section>';
  }
  function draw(k){
    pos=(k+24)%24;
    const g=Math.floor(pos/3),h=edge(g,pos%3);
    left(names,g);right(rows[g].near.map(i=>names[i]),pos%3);
    $("qnPos").textContent=(pos+1)+" / 24";
    $("qnPair").innerHTML=diagram(g,h,false)+diagram(image(h),image(g),true);
  }
  $("qnPrev").onclick=()=>draw(pos-1);
  $("qnNext").onclick=()=>draw(pos+1);
  $("qnReset").onclick=()=>draw(start);
  draw(start);
}

const orbitBoxViews=new Map([["text-7.2-leastframes",0],["text-7.2-leastnineforms",24],
  ["text-7.2-leastfiveforms",40],["text-7.2-leastcorner",40],["text-7.2-leasttotal",48],
  ["text-7.2-leastjoin",42],["text-7.2-leasttips",30],["text-7.2-leastlinks",24]]);
function orbitBoxPanel(){
  return '<figure class="viz" id="orbitBoxPanel">'+
    '<div class="vizBar"><label>连通分支的阶 <select id="obFilter"><option value="0">全部</option>'+
      [24,30,40,42,48].map(n=>'<option>'+n+'</option>').join("")+'</select></label>'+
      '<button id="obPrev">上一种</button><span id="obPos"></span><button id="obNext">下一种</button></div>'+
    '<div id="obSize"></div><div id="obWork"><div><div id="obTable"></div>'+
      '<div id="obCell" aria-live="polite"></div></div><div><div id="obGraph"></div>'+
      '<button id="obToggle"></button></div></div>'+
    '<figcaption>一个顶点代表一个轨道，点内的数字表示该轨道的顶点数。行列编号从 1 开始。点选一格，查看两个轨道之间的边。</figcaption></figure>';
}
function initOrbitBox(id){
  const tables=db.orbitBox.slice().sort((a,b)=>a.size-b.size),filter=$("obFilter"),sum=r=>r.reduce((a,b)=>a+b,0);
  let pos=0,data,x=0,y=0,leaves=true;
  function paint(){
    const {matrix:A,order:u,size}=data[pos],m=A.length,n=A[0].length,
      rows=A.map(sum),cols=A[0].map((_,j)=>sum(A.map(r=>r[j]))),b=sum(rows),
      tips=3*(m+n)-2*b,extra=leaves?tips:0,
      height=m===4?288:Math.max(m,n)===2?218:152,
      px=[tips?103:65,tips?237:275],py=(s,i)=>height*((i+.5)/(s?n:m)),
      shape=[],lines=[],light=[];
    $("obPos").textContent="第 "+(pos+1)+" 种，共 "+data.length+" 种";
    $("obSize").textContent="连通分支的阶 "+size+"　子群的阶 "+u+"　顶点轨道 "+(m+n+extra)+"　边轨道 "+(b+extra);
    $("obToggle").hidden=!tips;
    $("obToggle").textContent=leaves?"只看矩阵中的边":"补上度为 1 的顶点";
    $("obTable").innerHTML='<table><thead><tr><th></th>'+cols.map((_,i)=>'<th scope="col">'+(i+1)+'</th>').join("")+
      '<th scope="col">行和</th></tr></thead><tbody>'+A.map((r,i)=>'<tr><th scope="row">'+(i+1)+'</th>'+
        r.map((t,j)=>'<td><button data-ob="'+(i*n+j)+'" aria-pressed="'+(x===i&&y===j)+
          '" aria-label="A '+(i+1)+' '+(j+1)+' = '+t+'">'+t+'</button></td>').join("")+
        '<td>'+rows[i]+'</td></tr>').join("")+'</tbody><tfoot><tr><th scope="row">列和</th>'+
      cols.map(c=>'<td>'+c+'</td>').join("")+'<td><b>'+b+'</b></td></tr></tfoot></table>';
    const cells=Array.from($("obTable").querySelectorAll("button"));
    cells.forEach((btn,k)=>{
      btn.onclick=()=>{x=Math.floor(k/n);y=k%n;paint();
        $("obTable").querySelector('[aria-pressed=true]').focus({preventScroll:true});};
    });
    $("obCell").innerHTML='<b>A<sub>'+(x+1)+','+(y+1)+'</sub> = '+A[x][y]+'</b><div>'+
      (A[x][y]?"对应的边数　"+A[x][y]+" × "+u+" = "+(A[x][y]*u):"两个轨道之间没有边。")+
      '</div><div>矩阵中各项之和　'+b+'</div>';
    const node=(a,b,t,k,on)=>{
      const c=on?"var(--accent)":"var(--minor)";
      shape.push('<circle cx="'+a+'" cy="'+b+'" r="'+(k?18:15)+'" stroke="'+c+'" stroke-width="'+(on?2.6:1.3)+
        '" fill="'+(on?"var(--tint)":"var(--surface)")+'"/><text x="'+a+'" y="'+(b+1)+'" fill="'+c+'">'+t+'</text>');
    };
    [rows,cols].forEach((counts,s)=>counts.forEach((v,i)=>{
      const a=px[s],c=py(s,i),d=s?1:-1,on=(s?y:x)===i;
      node(a,c,u,true,on);
      shape.push('<text x="'+a+'" y="'+(c-27)+'" fill="'+(on?"var(--accent)":"var(--minor)")+'">'+(i+1)+'</text>');
      if(leaves)for(let k=0;k<3-v;k++){
        const z=a+d*73,h=c+(k-(2-v)/2)*48;
        node(z,h,u/3,false,false);
        lines.push('<path d="M'+a+' '+c+' L'+z+' '+h+'" stroke="var(--minor)" stroke-width="1.3" stroke-dasharray="4 3"/>');
      }
    }));
    A.forEach((r,i)=>r.forEach((t,j)=>{
      const u=py(0,i),v=py(1,j),on=i===x&&j===y;
      for(let k=0;k<t;k++){
        const off=(k-(t-1)/2)*45;
        (on?light:lines).push('<path d="M'+px[0]+' '+u+' Q170 '+((u+v)/2+off)+' '+px[1]+' '+v+
          '" fill="none" stroke="'+(on?"var(--warn)":"var(--minor)")+'" stroke-width="'+(on?3.5:1.55)+'" opacity="'+(on?1:.68)+'"/>');
      }
    }));
    $("obGraph").innerHTML='<svg viewBox="0 0 340 '+height+'" role="img" aria-label="顶点轨道 '+(m+n+extra)+
      ' · 边轨道 '+(b+extra)+'">'+lines.concat(light,shape).join("")+'</svg>';
  }
  function show(k){pos=(k+data.length)%data.length;x=y=0;leaves=true;paint();}
  function select(){
    data=tables.filter(z=>!Number(filter.value)||z.size===Number(filter.value));show(0);
  }
  filter.value=String(orbitBoxViews.get(id));filter.onchange=select;
  $("obToggle").onclick=()=>{leaves=!leaves;paint();};
  $("obPrev").onclick=()=>show(pos-1);
  $("obNext").onclick=()=>show(pos+1);
  select();
}

const edgeWalkViews=new Map(["walk","tally","flag","gain","cover","step","name"].map(k=>["text-7.2-least"+k,0]));
function edgeWalkPanel(){
  return '<figure class="viz" id="edgeWalkPanel">'+
    '<div class="vizBar"><label>起始边　群元素 <select id="ewG">'+
    Array.from({length:9},(_,i)=>'<option>'+i+'</option>').join("")+'</select></label>'+
    '<button id="ewReset">从头开始</button></div>'+
    '<div id="ewWork"><div id="ewGraph"></div><div id="ewTools">'+
    '<div id="ewCounts"></div><div id="ewInfo"></div>'+
    '<div class="vizBar"><label>走法 <select id="ewMode"><option value="all">全部</option>'+
    '<option value="back">回到起始边</option></select></label><span id="ewPos"></span></div>'+
    '<div class="vizBar"><button id="ewPrev">前一种</button><button id="ewNext">后一种</button></div>'+
    '<div id="ewBits"></div><div id="ewRoute"></div>'+
    '<div class="vizBar"><button id="ewBack">上一步</button><button id="ewStep">下一步</button>'+
    '<button id="ewFinish">走完</button></div><div aria-live="polite" id="ewNow"></div></div></div>'+
    '<figcaption>每条边用边轨道编号与群元素组成的有序对表示。X、X′ 为左部，Y、Y′ 为右部。每组六次换边均从左端点开始，随后左右交替。粗线表示当前边，虚线表示下一步可选的两条边。点选 0 或 1 可改变该步的选择。</figcaption></figure>';
}
function initEdgeWalk(){
  const {edges,returns}=db.edgeWalk,mode=$("ewMode"),g=$("ewG"),list=(n,f)=>Array.from({length:n},(_,i)=>f(i)),
    name=z=>"("+Math.floor(z/9)+","+z%9+")",bit=(k,t)=>(k>>(5-t))&1,adj=(z,s,t)=>edges[z][2+2*s+t];
  let orbit=0,now=0,pos=0,paths=[],start=0;
  function draw(path){
    const current=path[now],hot=now<6?[adj(current,now%2,0),adj(current,now%2,1)]:[],
      x=(s,i)=>i<9?(s?239:121):(s?29:331),y=i=>i<9?23+37*(3*(i%3)+Math.floor(i/3)):60+111*(i-9),
      line=[],active=[],shape=[];
    edges.forEach(([a,b],z)=>{
      const on=z===current,c=hot.includes(z),first=z===start,
        color=on?"var(--warn)":c?"var(--accent)":first?"var(--gold)":"var(--minor)",
        l=x(0,a),r=x(1,b),u=y(a),v=y(b),curve=a<9&&b<9&&a!==b,
        d=curve?"C"+(l+52)+" "+u+" "+(r-52)+" "+v+" "+r+" "+v:"L"+r+" "+v;
      (on||c||first?active:line).push('<path d="M'+l+' '+u+' '+d+'" stroke="'+color+
        '" fill="none" opacity="'+(on||c||first?1:.33)+'" stroke-width="'+(on?4:c||first?2.2:1.2)+
        '" '+(c?'stroke-dasharray="5 4"':'')+'><title>'+name(z)+'</title></path>');
    });
    for(const s of [0,1])for(let i=0;i<12;i++){
      const a=x(s,i),b=y(i),on=edges[current][s]===i,fixed=on&&now<6&&s===now%2,
        label=(s?"Y":"X")+(i>=9?"′":"")+(i%9),color=on?"var(--warn)":"var(--minor)";
      shape.push('<circle cx="'+a+'" cy="'+b+'" r="15" stroke="'+color+'" stroke-width="'+(on?2.3:1.1)+
        '" fill="'+(fixed?"var(--warn)":"var(--surface)")+'"/><text x="'+a+'" y="'+(b+.7)+
        '" fill="'+(fixed?"var(--surface)":on?color:"var(--ink)")+'">'+label+'</text>');
    }
    $("ewGraph").innerHTML='<svg viewBox="0 0 360 344" role="img" aria-label="当前边 '+name(current)+'">'+
      line.concat(active,shape).join("")+'</svg>';
  }
  function paint(){
    const {k,path}=paths[pos],z=path[now];
    $("ewCounts").innerHTML='<table><tr><th>边轨道</th>'+list(4,i=>'<td><button aria-pressed="'+(i===orbit)+
      '" data-ew="'+i+'">'+i+'</button></td>').join("")+'</tr><tr><th>返回走法数</th>'+
      returns.map((v,i)=>'<td class="'+(i===orbit?"ewOn":"")+'">'+v+'</td>').join("")+'</tr></table>';
    $("ewCounts").querySelectorAll("button").forEach((b,i)=>b.onclick=()=>{orbit=i;reset();
      $("ewCounts").querySelector('[aria-pressed=true]').focus({preventScroll:true});});
    $("ewInfo").textContent="起始边 "+name(start)+"　"+returns[orbit]+" / 64";
    $("ewPos").textContent="第 "+(pos+1)+" 种，共 "+paths.length+" 种";
    $("ewBits").innerHTML=list(6,i=>'<button aria-label="第 '+(i+1)+' 步 '+bit(k,i)+'" class="'+
      (i===now?"ewOn":i<now?"ewDone":"")+'">'+bit(k,i)+'</button>').join("");
    $("ewBits").querySelectorAll("button").forEach((btn,i)=>btn.onclick=()=>{
      const dest=k^(1<<(5-i));
      if(mode.value!=="all"){mode.value="all";fill();}
      pos=dest;now=i+1;paint();$("ewBits").querySelectorAll("button")[i].focus({preventScroll:true});
    });
    $("ewRoute").innerHTML=path.map((v,i)=>'<span class="'+(i===now?"ewOn":"")+'">'+name(v)+'</span>').join(" → ");
    $("ewBack").disabled=now===0;
    $("ewStep").disabled=$("ewFinish").disabled=now===6;
    $("ewNow").innerHTML='换边次数 '+now+'　当前边 <b>'+name(z)+'</b><br>'+
      (now===6?(z===start?"回到起始边。":"未回到起始边。"):
      (now%2?"在右端点换边":"在左端点换边")+'　0 → '+name(adj(z,now%2,0))+'　1 → '+name(adj(z,now%2,1)));
    draw(path);
  }
  function fill(){
    start=9*orbit+Number(g.value);
    paths=list(64,k=>{
      const path=[start];for(let i=0;i<6;i++)path.push(adj(path[i],i%2,bit(k,i)));
      return {k,path};
    }).filter(({path})=>mode.value==="all"||path[6]===start);
  }
  function reset(){pos=now=0;fill();paint();}
  function cycle(step){pos=(pos+paths.length+step)%paths.length;paint();}
  $("ewReset").onclick=()=>{now=0;paint();};
  $("ewBack").onclick=()=>{now--;paint();};
  $("ewStep").onclick=()=>{now++;paint();};
  $("ewFinish").onclick=()=>{now=6;paint();};
  $("ewPrev").onclick=()=>cycle(-1);
  $("ewNext").onclick=()=>cycle(1);
  mode.onchange=g.onchange=reset;
  mode.value="back";reset();
}

const orbitAuditViews=new Map([["census",0],["filter",0],["all",0],["anchor",1],["cyclic",0],
  ["plane",1],["cycfive",16],["witness",-1],["rest",-2],["reduce",0]].map(([k,v])=>["text-7.2-least"+k,v]));
function orbitAuditPanel(){
  return '<figure class="viz" id="orbitAuditPanel"><div class="vizBar">'+
    '<select id="oaKind" aria-label="全部取值"></select><select id="oaBlock" aria-label="选取换边表"></select></div>'+
    '<div class="vizBar"><button id="oaPrev">上一组</button><label>第 <input type="number" id="oaPos" min="1" step="1">'+
    ' 组，共 <span id="oaLength"></span> 组</label><button id="oaNext">下一组</button></div>'+
    '<div id="oaReport" aria-live="polite"></div><div id="oaWork"><div id="oaGrid"></div>'+
    '<div id="oaExplain"><div id="oaRule"></div><div id="oaEdge"></div><div id="oaAction"></div></div></div>'+
    '<figcaption>每格表示一条边。行号 i 是边轨道编号，fᵢ 是该轨道所取的群元素。列号是群元素。选取任意一格，查看这条边在两端的换边结果。'+
    '<span id="oaPair"></span></figcaption></figure>';
}
function initOrbitAudit(id){
  const list=(n,f)=>Array.from({length:n},(_,i)=>f(i)),names=["全部取值","返回走法数不同","图不连通","两部可互换"],
    group={5:"ℤ₅",9:"ℤ₉",33:"ℤ₃ × ℤ₃"},kind=$("oaKind"),block=$("oaBlock"),input=$("oaPos"),
    option=(i,t)=>'<option value="'+i+'">'+t+'</option>',first=orbitAuditViews.get(id),
    batches=db.orbitAudit,entries=batches.flatMap((data,b)=>{
      const known=new Map(data.other.map((f,i)=>[f.join(","),data.cases[i]]));
      return data.options.reduce((xs,r)=>xs.flatMap(t=>r.map(g=>t.concat(g))),[[]]).map(f=>{
        const cert=known.get(f.join(","));
        return {b,f,cert,verdict:cert?(cert.split?2:3):1};
      });
    }),size=b=>db.orbitBox[batches[b].matrix].size;
  let items=[],pos=0,cur=0;
  function paint(){
    const {b,f,cert,verdict}=items[pos],{slots,tests,group:k}=batches[b],u=k===5?5:9,
      label=g=>k===33?String(g%3)+Math.floor(g/3):String(g),
      add=(g,h,s=1)=>k===33?(g%3+s*(h%3)+3)%3+3*((Math.floor(g/3)+s*Math.floor(h/3)+3)%3):(g+s*h+u)%u,
      bias=i=>slots[i].every(Boolean)?f[i]:0,
      name=z=>"("+Math.floor(z/u)+","+label(z%u)+")",
      image=z=>cert.rows[Math.floor(z/u)]*u+add(cert.perm[z%u],cert.shift[Math.floor(z/u)]),
      moves=list(f.length*u,z=>{
        const i=Math.floor(z/u),g=z%u;
        return slots[i].map((seat,s)=>!seat?[1,-1].map(t=>i*u+add(g,f[i],t)):
          slots.flatMap((p,j)=>i!==j&&p[s]===seat?[j*u+(s?add(add(g,bias(i)),bias(j),-1):g)]:[]));
      }),counts=new Map();
    function count(n,i){
      const key=n+":"+i;
      if(!counts.has(key)){
        let walk=[i*u];
        for(let t=0;t<n;t++)walk=walk.flatMap(z=>moves[z][t%2]);
        counts.set(key,walk.filter(z=>z===i*u).length);
      }
      return counts.get(key);
    }
    const clash=cert?null:tests.find(([n,i,j])=>count(n,i)!==count(n,j)),swap=verdict===3;
    block.value=b;input.value=pos+1;input.max=items.length;
    $("oaLength").textContent=items.length;
    $("oaReport").innerHTML='阶 '+size(b)+'　群 '+group[k]+'　<b>'+names[verdict]+'</b>';
    $("oaPair").textContent=k===33?"每处两位数字分别表示模 3 的两个坐标。":"";
    $("oaGrid").innerHTML='<table><thead><tr><th>i</th><th>fᵢ</th>'+
      list(u,g=>'<th>'+label(g)+'</th>').join("")+(clash?'<th>次数</th>':"")+'</tr></thead><tbody>'+
      f.map((a,i)=>'<tr class="'+(clash&&clash.slice(1).includes(i)?"oaBad":"")+'"><th>'+i+'</th><td>'+label(a)+'</td>'+
        list(u,g=>{
          const z=i*u+g,hot=swap&&image(cur)===z,split=cert?.split&&cert.perm.includes(g);
          return '<td><button aria-label="'+name(z)+'" aria-pressed="'+(z===cur)+'" class="'+
            (hot?'oaImage':split?'oaShade':'')+'">'+label(g)+'</button></td>';
        }).join("")+(clash?'<td>'+count(clash[0],i)+'</td>':"")+'</tr>').join("")+'</tbody></table>';
    $("oaGrid").querySelectorAll("button").forEach((btn,z)=>btn.onclick=()=>{
      cur=z;paint();$("oaGrid").querySelector('[aria-pressed=true]').focus({preventScroll:true});
    });
    $("oaRule").innerHTML=clash?'先在左端点换边，交替换边 '+clash[0]+' 次。<br>加粗的两行返回走法数不同。<br>'+
      clash.slice(1).map(i=>name(i*u)+'　<b>'+count(clash[0],i)+'</b>').join("　"):
      swap?'(i,g) ↦ (π(i), σ(g)+dᵢ)<br>π('+Math.floor(cur/u)+') = '+cert.rows[Math.floor(cur/u)]+
      '　σ('+label(cur%u)+') = '+label(cert.perm[cur%u])+'　dᵢ = '+label(cert.shift[Math.floor(cur/u)]):
      'g ∈ {'+cert.perm.map(label).join(", ")+'}<br>换边前后底色相同。';
    $("oaEdge").innerHTML='原边 <b>'+name(cur)+'</b>'+(swap?'　像 <strong>'+name(image(cur))+'</strong>':"");
    const pair=v=>v.map(z=>'<span>'+name(z)+'</span>').join(" ");
    $("oaAction").innerHTML=moves[cur].map((v,s)=>'<div>'+(s?"右":"左")+'端点　'+pair(v)+
      (swap?'<br>像的'+(s?"左":"右")+'端点　'+pair(v.map(image)):"")+'</div>').join("");
  }
  function jump(n){pos=(n+items.length)%items.length;cur=0;paint();}
  function filter(start){
    items=entries.filter(t=>!Number(kind.value)||t.verdict===Number(kind.value));
    const bs=[...new Set(items.map(t=>t.b))];
    block.innerHTML=bs.map(b=>option(b,"表 "+(batches[b].matrix+1)+"　"+size(b)+" 阶　"+group[batches[b].group])).join("");
    jump(Math.max(0,items.findIndex(t=>t.b===start)));
  }
  kind.innerHTML=names.map((name,i)=>option(i,name+"（"+entries.filter(t=>!i||t.verdict===i).length+" 组）")).join("");
  kind.onchange=()=>filter(Number(block.value));
  block.onchange=()=>jump(items.findIndex(t=>t.b===Number(block.value)));
  input.onchange=()=>jump(Math.max(0,Math.min(items.length-1,Math.trunc(Number(input.value))-1)));
  $("oaPrev").onclick=()=>jump(pos-1);
  $("oaNext").onclick=()=>jump(pos+1);
  kind.value=first===-1?3:first===-2?2:0;filter(first);
}

const grayLiftViews=new Map(["cover","step","return","total","count","laps"].map(k=>["text-7.2-many"+k,0]));
function grayLiftPanel(){
  return '<figure class="viz" id="grayLiftPanel"><div class="vizBar">'+
    '<label>模数 p <select id="glPrime">'+db.grayLift.sizes.map(([n])=>'<option>'+n+'</option>').join("")+
    '</select></label><button id="glReset">从头开始</button><button id="glBack">退一步</button>'+
    '<button id="glGo">走一步</button><button id="glLap">走一周</button>'+
    '<button id="glFinish">走完 p 周</button></div>'+
    '<div id="glWork"><div id="glRing"></div><div id="glHelp">'+
    '<div id="glCount"></div><input type="range" id="glRange" min="0" step="1" aria-label="已走步数">'+
    '<div id="glStatus" aria-live="polite"></div><div id="glNumbers"></div>'+
    '<div id="glDetails"></div><div id="glOrder"></div></div></div>'+
    '<figcaption>图中只画出 Gray 图的一个 8 圈。星号表示该直线上可以改变的坐标。由点到直线取正向，'+
    '每条边上的净经过次数都按模 p 计算。点选一条边，查看两个方向各经过多少次。</figcaption></figure>';
}
function initGrayLift(){
  const {ring,sizes}=db.grayLift,triples=db.semi.triples,prime=$("glPrime"),bar=$("glRange"),
    pos=(i,r)=>[180+r*Math.sin(i*Math.PI/4),180-r*Math.cos(i*Math.PI/4)],
    labels=ring.map(v=>{
      if(v<27)return triples[v].join("");
      const [i,a,b]=triples[v-27],l=["∗","∗","∗"];
      l[(i+1)%3]=a;l[(i+2)%3]=b;return l.join("");
    });
  let step=0,chosen=0;
  function paint(){
    const [p,order]=sizes[prime.selectedIndex],k=step%8,laps=Math.floor(step/8),done=laps===p,
      uses=ring.map((_,i)=>laps+Number(i<k)),counts=uses.map((n,i)=>((i%2?-n:n)%p+p)%p),
      paths=[],nodes=[],value=[];
    bar.max=p*8;bar.value=step;
    $("glBack").disabled=$("glReset").disabled=!step;
    $("glLap").disabled=$("glGo").disabled=$("glFinish").disabled=done;
    ring.forEach((_,i)=>{
      const a=(i+1)%8,[x,y]=pos(i,150),[u,v]=pos(a,150),[tx,ty]=pos(i+.5,110),
        selected=i===chosen,active=i===k,edge=selected?"var(--warn)":counts[i]?"var(--accent)":"var(--minor)",
        point=active?"var(--warn)":i%2?"var(--accent)":"var(--ink)";
      paths.push('<g data-gl="'+i+'" role="button" tabindex="0" aria-label="'+labels[i]+' → '+labels[a]+
        '"><path d="M'+x+' '+y+' L'+u+' '+v+'" stroke="transparent" stroke-width="28"/>'+
        '<path d="M'+x+' '+y+' L'+u+' '+v+'" stroke="'+edge+'" stroke-width="'+(selected?4:2)+'"/>'+
        '<path transform="translate('+((x+u)/2)+' '+((y+v)/2)+') rotate('+(22.5+45*i)+
        ')" d="M-5 -6L7 0L-5 6Z" fill="'+edge+'"/></g>');
      value.push('<text x="'+tx+'" y="'+ty+'" fill="'+edge+'" font-weight="'+(selected?700:500)+'">'+counts[i]+'</text>');
      const fill=active?"var(--warn)":"var(--surface)",attrs=' stroke="'+point+'" fill="'+fill+'" stroke-width="2"/>';
      nodes.push((i%2?'<rect x="'+(x-25)+'" y="'+(y-18)+'" width="50" height="36" rx="5"':
        '<circle cx="'+x+'" cy="'+y+'" r="24"')+attrs+'<text x="'+x+'" y="'+y+
        '" fill="'+(active?"var(--surface)":point)+'">'+labels[i]+'</text>');
    });
    $("glRing").innerHTML='<svg viewBox="0 0 360 360" aria-label="Gray 图中的一个 8 圈">'+
      paths.concat(value,nodes).join("")+'<text x="180" y="161" fill="var(--minor)">已走周数</text>'+
      '<text x="180" y="198" font-size="28" fill="var(--ink)">'+laps+' / '+p+'</text></svg>';
    $("glCount").innerHTML='已走步数 <b>'+step+'</b> / '+8*p+'　'+(k%2?'直线 ':'点 ')+'<b>'+labels[k]+'</b>';
    $("glStatus").textContent=done?"已回到新图的起点。":step===0?"起点为 000，所有分量均为零。":
      k===0?"已回到原图的出发点，但新图中还有非零分量。":"下一条边　"+labels[k]+" → "+labels[(k+1)%8];
    $("glNumbers").innerHTML=counts.map((n,i)=>'<button data-gl="'+i+'" aria-label="'+labels[i]+' → '+
      labels[(i+1)%8]+'　'+n+'" aria-pressed="'+(chosen===i)+'">'+n+'</button>').join("");
    const a=chosen%2?(chosen+1)%8:chosen,b=chosen%2?chosen:chosen+1,
      f=chosen%2?0:uses[chosen],r=uses[chosen]-f;
    $("glDetails").innerHTML='点 '+labels[a]+' → 直线 '+labels[b]+'<br>正向 '+f+' 次　反向 '+r+
      ' 次<br>净经过次数　'+f+' − '+r+' ≡ <b>'+counts[chosen]+'</b> (mod '+p+')';
    $("glOrder").innerHTML='新图的阶　54 × '+p+'<sup>28</sup><br><strong>'+order+'</strong>';
    $("grayLiftPanel").querySelectorAll("[data-gl]").forEach(btn=>{
      const pick=()=>{
        chosen=Number(btn.dataset.gl);
        const tag=btn.tagName;
        paint();
        $("grayLiftPanel").querySelector(tag+'[data-gl="'+chosen+'"]').focus({preventScroll:true});
      };
      btn.onclick=pick;
      if(btn.tagName==="g")btn.onkeydown=e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();pick();}};
    });
  }
  const go=n=>{step=Math.min(Number(prime.value)*8,Math.max(0,n));paint();};
  bar.oninput=()=>go(Number(bar.value));
  prime.onchange=$("glReset").onclick=()=>{chosen=0;go(0);};
  $("glBack").onclick=()=>go(step-1);
  $("glGo").onclick=()=>go(step+1);
  $("glLap").onclick=()=>go(step+8);
  $("glFinish").onclick=()=>go(Number(prime.value)*8);
  paint();
}

const satNetViews=new Map(["text-2.6-steiner","text-2.6-truth","text-2.6-choices","text-2.6-limit",
  "text-2.6-meets","text-2.6-convert","text-2.4-sat"].map(id=>[id,0]));
function satNetPanel(){
  return '<figure class="viz" id="satNetPanel"><div class="vizBar">'+
    '<button id="snFirst">公式一</button><button id="snSecond">公式二</button>'+
    '<button id="snPrev">上一个</button><button id="snNext">下一个</button></div>'+
    '<div id="snFormula"></div><div id="snGrid"><div><div id="snGraph"></div>'+
    '<div class="vizBar"><button id="snToggle"></button></div></div>'+
    '<div><div id="snRows"></div><div id="snResult"></div></div></div>'+
    '<div id="snState" aria-live="polite"></div><figcaption>按顺序给出三个变元的值，1 表示真，0 表示假。'+
    '点选一个备选顶点，可以改变相应变元的真值。实心点表示选中的备选顶点。选取一行，查看相应的图。</figcaption></figure>';
}
function initSatNet(){
  const digits="₁₂₃₄",code=w=>w.map(Number).join(""),lit=(i,b)=>(b?"":"¬")+"x"+digits[i],cl=i=>"C"+digits[i];
  let which=0,pos=4,all=true;
  function paint(){
    const {rows,answers}=db.satNet[which],[w,hits]=answers[pos],n=rows.length,ok=r=>r.every(t=>t.length),
      skipped=hits.map((t,i)=>!t.length?cl(i):"").filter(Boolean),
      winners=answers.filter(([,h])=>ok(h)).map(([v])=>code(v)),links=[],strong=[],nodes=[];
    $("snFirst").setAttribute("aria-pressed",!which);
    $("snSecond").setAttribute("aria-pressed",!!which);
    $("snToggle").textContent=all?"只看所选的边":"全部边";
    $("snFormula").innerHTML=rows.map((a,i)=>'<span class="'+(hits[i].length?'':'miss')+'"><small>'+cl(i)+
      '</small>('+a.map(([j,b])=>lit(j,b)).join(' ∨ ')+')</span>').join(" ∧ ");
    const point=(x,y,s,cls="",attr="")=>nodes.push('<g class="'+cls+'" transform="translate('+x+' '+y+')" '+attr+
        '><circle r="20"/><text y="1">'+s+'</text></g>'),
      edge=(p,b)=>{if(all||b)(b?strong:links).push('<path d="'+p+'"/>')},
      offer=(j,b)=>30+j*118+(b?0:58);
    point(177,25,"根");
    for(let j=0;j<3;j++){
      const u=59+118*j;
      point(u,171,"x"+digits[j]);
      for(const b of [true,false]){
        const x=offer(j,b),active=w[j]===b;
        edge("M177 25 L"+x+" 107",active);
        edge("M"+x+" 107 L"+u+" 171",active);
        point(x,107,lit(j,b),active?"selected":"unused",'role="button" tabindex="0" aria-label="'+
          lit(j,b)+'" aria-pressed="'+active+'" data-offer="'+j+'"');
      }
    }
    rows.forEach((row,i)=>{
      const x=354*(i+.5)/n;
      point(x,282,cl(i),hits[i].length?"":"miss");
      row.forEach(([j,b])=>{
        const u=offer(j,b);
        edge("M"+u+" 107 V196 L"+x+" 282",w[j]===b&&hits[i][0]===j);
      });
    });
    $("snGraph").innerHTML='<svg viewBox="0 0 354 310" aria-label="指定顶点与备选顶点"><g class="unselected">'+
      links.join('')+'</g><g class="included">'+strong.join('')+'</g>'+nodes.join('')+'</svg>';
    $("snRows").innerHTML='<table><thead><tr><th>赋值</th>'+rows.map((_,i)=>'<th>'+cl(i)+'</th>').join('')+
      '</tr></thead><tbody>'+answers.map(([v,h],i)=>'<tr data-sat="'+i+'" class="'+(i===pos?'current':'')+
        '"><th><button aria-pressed="'+(i===pos)+'">'+code(v)+'</button></th>'+
        h.map(t=>t.length?'<td aria-label="已满足">✓</td>':'<td class="miss" aria-label="未满足">×</td>').join('')+'</tr>').join('')+
      '</tbody></table>';
    $("snResult").textContent="满足公式的赋值　"+(winners.join("、")||"无");
    $("snState").innerHTML='所选边数 <b>'+strong.length+'</b>　边数上界 <b>'+(n+6)+'</b><br>'+
      (ok(hits)?'每个已满足的子句只取一条边。加粗的边构成一棵包含全部指定顶点的子树。':
        '<span class="miss">与根不连通的子句顶点　'+skipped.join("、")+'</span>');
  }
  $("snFirst").onclick=()=>{which=0;paint()};
  $("snSecond").onclick=()=>{which=1;paint()};
  $("snNext").onclick=()=>{pos=(pos+1)%8;paint()};
  $("snPrev").onclick=()=>{pos=(pos+7)%8;paint()};
  $("snToggle").onclick=()=>{all=!all;paint()};
  $("snRows").onclick=e=>{
    const tr=e.target.closest("[data-sat]");
    if(tr){pos=+tr.dataset.sat;paint();$("snRows").querySelector(".current button").focus({preventScroll:true})}
  };
  function toggle(e){
    const g=e.target.closest("[data-offer]");
    if(!g)return;
    const label=g.getAttribute("aria-label");
    pos^=4>>Number(g.dataset.offer);
    paint();
    $("snGraph").querySelector('g[aria-label="'+label+'"]').focus({preventScroll:true});
  }
  $("snGraph").onclick=toggle;
  $("snGraph").onkeydown=e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();toggle(e)}};
  paint();
}

const tourLinesViews=new Map(["hamilton","rows","walk","detour","clauses","triple","conflict","truthread",
  "ids","neighbors","four","output","bicolor","restricted","tourcases"].map(k=>["text-2.4-"+k,0]));
function tourLinesPanel(){
  return '<figure class="viz" id="tourLinesPanel">'+
    '<div class="vizBar"><button id="tlFirst">公式一</button><button id="tlSecond">公式二</button>'+
    '<span>赋值</span><select id="tlValue" aria-label="赋值">'+Array.from({length:8},(_,i)=>
      '<option value="'+i+'">'+i.toString(2).padStart(3,"0")+'</option>').join('')+'</select></div>'+
    '<div id="tlTerms"></div><div id="tlOverall"></div><div id="tlRows"></div>'+
    '<div class="vizBar" id="tlSteps"><button id="tlStart">从头开始</button><button id="tlPrev">前一步</button>'+
    '<button id="tlNext">后一步</button><button id="tlFinish">走完一周</button></div>'+
    '<div id="tlTrack"><input type="range" id="tlChoose" min="0" aria-label="已走步数"><output id="tlIndex"></output></div>'+
    '<div id="tlEdges" aria-live="polite"></div>'+
    '<figcaption>选取一个赋值，或点选行首的变元改变行进方向。向右表示真，向左表示假。附加行固定向右。'+
    '每组三点，方框标出经过的子句顶点。图中只画出各行内的路线。点选顶点可查看它的出邻点。'+
    '无向图中的顶点按编号的奇偶性染色。</figcaption></figure>';
}
function initTourLines(){
  const digit="₁₂₃₄",sub=i=>"C"+digit[i],term=i=>"x"+digit[i];
  let which=0,v=4,step=0;
  function show(){
    const {arcs,paths}=db.tourLines[which],path=paths[v],{rows,answers}=db.satNet[which],
      [w,hits]=answers[v],n=rows.length,miss=hits.map((a,i)=>a.length?"":sub(i)).filter(Boolean),
      here=path[step%path.length],next=path[(step+1)%path.length],done=step===path.length,
      name=i=>i<n?sub(i)+" ("+i+")":i<n+4?"入口 "+i:String(i);
    $("tlFirst").setAttribute("aria-pressed",!which);
    $("tlSecond").setAttribute("aria-pressed",!!which);
    $("tlValue").value=v;
    $("tlTerms").innerHTML=rows.map((r,i)=>'<span class="'+(hits[i].length?"":"miss")+'"><small>'+sub(i)+'</small>('+
      r.map(([j,b])=>(b?"":"¬")+term(j)).join(" ∨ ")+')</span>').join(" ∧ ");
    $("tlOverall").innerHTML='经过的顶点数<br>有向图 <b>'+path.length+' / '+arcs.length+'</b>　无向图 <b>'+path.length*4+' / '+
      arcs.length*4+'</b><br>'+(miss.length?'<span class="miss">没有经过的子句顶点　'+miss.join("、")+'</span>':
      '恰好经过每个顶点一次，回到起点。');
    function oneRow(j){
      const right=j===3||w[j],dir=right?1:-1,gap=88,W=gap*(n+1)+56,base=n+4+3*j*(n+1),
        start=right?24:W-24,Y=48,
        pts=[[n+j,start,Y]],lines=[],nodes=[];
      for(let k=0;k<=n;k++){
        const t=right?k:n-k;
        for(let u=0;u<3;u++){
          const z=right?u:2-u;
          pts.push([base+t*3+z,start+dir*(42+gap*k+u*20),Y]);
        }
        const i=right?t:t-1;
        if(i>=0&&i<n&&hits[i][0]===j)pts.push([i,start+dir*(106+gap*k),16]);
      }
      pts.forEach(([id,x,y],k)=>{
        const key=path.indexOf(id),st=key<step?"past":"",type=id<n?"clause":k===0?"gate":"ordinary",
          mark=id===here?"active":id===next?"future":st;
        if(k){
          const [prev,u,t]=pts[k-1];
          lines.push('<path d="M'+u+' '+t+'L'+x+' '+y+'" class="'+(prev===here?"active":key<=step?"past":"")+'"/>');
        }
        const shape=type==="ordinary"?'<circle r="6.6"/><rect x="-10" y="-14" width="20" height="28" class="hit"/>':
          '<rect x="-20" y="-12" width="40" height="24" rx="5"/><text y="1">'+(k?sub(id):"入口")+'</text>';
        nodes.push('<g transform="translate('+x+' '+y+')" data-tl-node="'+id+'" role="button" aria-label="'+name(id)+
          '" class="'+type+' '+mark+'" tabindex="0"><title>'+name(id)+'</title>'+shape+'</g>');
      });
      const head=j===3?'<span>附加行</span>':'<button data-tl-toggle="'+j+'" aria-pressed="'+right+'">'+term(j)+' = '+Number(right)+'</button>';
      return '<div class="tlLine">'+head+'<svg viewBox="0 0 '+W+' 65"><g>'+lines.join('')+'</g>'+
        '<text class="dir" x="'+start+'" y="17">'+(right?"→":"←")+'</text>'+nodes.join('')+'</svg></div>';
    }
    $("tlRows").innerHTML=[0,1,2,3].map(oneRow).join("");
    $("tlChoose").max=path.length;
    $("tlChoose").value=step;
    $("tlIndex").textContent=step+" / "+path.length;
    $("tlStart").disabled=$("tlPrev").disabled=step===0;
    $("tlNext").disabled=$("tlFinish").disabled=done;
    function part(i){return '<span class="tlPart">'+[0,1,2,3].map(t=>'<b>'+ (4*i+t)+'</b>').join('—')+'</span>'}
    $("tlEdges").innerHTML=(done?'<b>回到起点</b>　':'')+'当前顶点 <b>'+name(here)+'</b>　下一顶点 <b>'+name(next)+
      '</b><br>出邻点　'+arcs[here].join("、")+
      '<div id="tlCard"><div>原图中的弧 <strong>'+here+' → '+next+'</strong></div>'+
      '<div>对应的无向边 <strong>'+(here*4+3)+' — '+(next*4)+'</strong></div></div>'+
      '<div id="tlPorts">'+part(here)+'<span>━</span>'+part(next)+'</div>';
  }
  const reset=()=>{step=0;show()};
  $("tlFirst").onclick=()=>{which=0;reset()};
  $("tlSecond").onclick=()=>{which=1;reset()};
  $("tlValue").onchange=e=>{v=Number(e.target.value);reset()};
  $("tlPrev").onclick=()=>{step--;show()};
  $("tlNext").onclick=()=>{step++;show()};
  $("tlStart").onclick=reset;
  $("tlFinish").onclick=()=>{step=db.tourLines[which].paths[v].length;show()};
  $("tlChoose").oninput=e=>{step=Number(e.target.value);show()};
  function pick(e){
    const button=e.target.closest("[data-tl-toggle]"),node=e.target.closest("[data-tl-node]");
    if(!button&&!node)return;
    let key;
    if(button){
      const j=button.dataset.tlToggle;
      v^=4>>j;step=0;key='[data-tl-toggle="'+j+'"]';
    }else{
      const id=Number(node.dataset.tlNode);
      step=db.tourLines[which].paths[v].indexOf(id);key='[data-tl-node="'+id+'"]';
    }
    show();
    $("tlRows").querySelector(key).focus({preventScroll:true});
  }
  $("tlRows").onclick=pick;
  $("tlRows").onkeydown=e=>{
    if(e.target.closest("[data-tl-node]")&&(e.key==="Enter"||e.key===" ")){e.preventDefault();pick(e)}
  };
  show();
}

const twoMatchViews=new Map([
  ["text-6.2-pairlist",1],["text-6.2-fourtotal",0],["text-6.2-rematch",2]
]);
function twoMatchPanel(){
  return '<figure class="viz" id="twoMatchPanel"><div class="vizBar" id="twoMatchPair"></div>'+
    '<div class="vizBar" id="twoMatchMode"></div><div id="twoMatchBody">'+
    '<div><div id="twoMatchCycles"></div><div id="twoMatchSelected" aria-live="polite"></div></div>'+
    '<div id="twoMatchMatrix"></div></div><figcaption id="twoMatchNote"></figcaption></figure>';
}
function initTwoMatch(id){
  const panel=$("twoMatchPanel"),data=db.twoMatch,a=data.edges;
  const ink=["var(--minor)","#066e60","#b03e27","#3a4eb3","#853897","#916206","#11688e","#a02c62","#437324"];
  let n=1,mode=twoMatchViews.get(id),which=0;
  const vertex=x=>"x"+"₁₂₃₄₅₆₇₈"[x];
  const chip=c=>'<b style="--pen:'+ink[c]+'">'+c+'</b>';
  const step=(x,c)=>a[x].indexOf(c);
  const list=(x,y,t)=>[1,2,3,4].filter(c=>c!==t[x][x]&&c!==t[y][y]);
  const controls=$("twoMatchPair");
  controls.innerHTML='<strong>K₂(4)</strong>'+pairButton("tmturn",-1,"上一个")+
    '<select aria-label="选取两个颜色类">'+data.cases.map(({pair},i)=>
      '<option value="'+i+'">'+pair.join(" 和 ")+'</option>').join("")+'</select>'+
    pairButton("tmturn",1,"下一个")+'<span></span>';
  const select=controls.querySelector("select");
  function draw(){
    const {pair,table:t}=data.cases[n];
    select.value=n;
    controls.querySelector("span").textContent="第 "+(n+1)+" 组，共 "+data.cases.length+" 组";
    $("twoMatchMode").innerHTML=["原边染色","可选颜色","全染色"].map((s,i)=>pairButton("tmmode",i,s,mode===i)).join("");
    const done=new Set(),cycles=[],edges=[];
    for(let s=0;s<8;s++){
      if(done.has(s))continue;
      const l=step(s,pair[0]),r=step(s,pair[1]),v=[s,l,step(l,pair[1]),r];
      const cells=v.map((x,i)=>{
        done.add(x);
        const y=v[(i+1)%4],id=edges.push([x,y])-1;
        const label=mode===1?list(x,y,t):[mode?t[x][y]:a[x][y]];
        return '<span class="tmNode" style="grid-area:'+["1/1","1/3","3/3","3/1"][i]+
          ';--pen:'+(mode?ink[t[x][x]]:"var(--minor)")+'">'+vertex(x)+'</span>'+
          '<button style="grid-area:'+["1/2","2/3","3/2","2/1"][i]+'" data-tmedge="'+id+
          '" aria-label="'+vertex(x)+vertex(y)+' '+label.join("、")+'" aria-pressed="'+(id===which)+'">'+
          label.map(chip).join("")+'</button>';
      });
      cycles.push('<div class="tmCycle">'+cells.join("")+'</div>');
    }
    $("twoMatchCycles").innerHTML=cycles.join("");
    const [x,y]=edges[which];
    $("twoMatchSelected").innerHTML='<strong>'+vertex(x)+vertex(y)+'</strong> 原来的颜色 '+chip(a[x][y])+
      '<br>两端点的颜色 '+chip(t[x][x])+chip(t[y][y])+'　剩下的颜色 '+list(x,y,t).map(chip).join("")+
      (mode===2?'　新颜色 '+chip(t[x][y]):"");
    const row=(i,j)=>{
      const h=edges.findIndex(e=>e.includes(i)&&e.includes(j)&&i!==j);
      const k=mode===0?a[i][j]:mode===1&&h>=0?0:t[i][j];
      const mark=k?chip(k):h>=0?"?":"";
      if(h<0)return '<td class="'+(i===j?"tmDiagonal":"")+'">'+mark+'</td>';
      return '<td><button data-tmpick="'+h+'" aria-label="'+vertex(i)+vertex(j)+'" aria-pressed="'+(which===h)+'">'+mark+'</button></td>';
    };
    $("twoMatchMatrix").innerHTML='<table><thead><tr><th></th>'+a.map((_,j)=>'<th>'+vertex(j)+'</th>').join("")+
      '</tr></thead><tbody>'+a.map((r,i)=>'<tr><th>'+vertex(i)+'</th>'+r.map((_,j)=>row(i,j)).join("")+'</tr>').join("")+'</tbody></table>';
    $("twoMatchNote").textContent="图中画出所选两个匹配的 8 条边。点选一条边，查看它的两种可选颜色。"+
      ["所选两个匹配各有 4 条边。","其余四个匹配依次改用颜色 5 至 8。","表中对角线列出顶点的颜色，其余各格列出相应边的颜色。每行的 7 个颜色编号互不相同。"][mode];
  }
  select.onchange=()=>{n=Number(select.value);which=0;draw()};
  panel.onclick=ev=>{
    const b=ev.target.closest("button");
    if(!b)return;
    const d=b.dataset;
    if(d.tmturn!==undefined){n=(n+data.cases.length+Number(d.tmturn))%data.cases.length;which=0}
    else if(d.tmmode!==undefined)mode=Number(d.tmmode);
    else which=Number(d.tmedge??d.tmpick);
    draw();
    if(ev.detail===0){
      const [key,val]=Object.entries(d)[0];
      panel.querySelector('[data-'+key+'="'+val+'"]').focus({preventScroll:true});
    }
  };
  draw();
}

const delayedViews=new Map([
  ["text-6.2-totalnine",2],["text-6.2-totalcapacity",2],
  ["text-6.2-totalfuture",1],["text-6.2-totalextra",3]
]);
function delayedPanel(){
  return '<figure class="viz" id="delayedPanel"><div class="vizBar" id="dlSteps"></div>'+
    '<div class="vizBar" id="dlCases"></div><div id="dlBody"><div><div id="dlDiagram"></div>'+
    '<div id="dlLegend"></div></div><div><div id="dlTable"></div>'+
    '<div aria-live="polite" id="dlSelection"></div></div></div>'+
    '<div class="vizBar" id="dlRule"></div><div id="dlStatus" aria-live="polite"></div>'+
    '<figcaption id="dlNote"></figcaption></figure>';
}
function initDelayed(id){
  const {links,vertices,base,stages}=db.delayed,panel=$("delayedPanel");
  const coords=[[170,192],[237,26],[103,26],[88,238],[48,115],[170,115],[292,115],[252,238]];
  const ink=["","#066e60","#b03e27","#3a4eb3","#853897","#916206","#11688e","#a02c62","#437324","#594878"];
  const chip=c=>'<b style="--paint:'+ink[c]+'">'+c+'</b>';
  let phase=delayedViews.get(id),n=0,v=0,limit=id==="text-6.2-totalcapacity"?1:2;
  let plan=stages[n].arcs.slice();
  function draw(){
    const which=stages.findIndex(s=>s.arcs.every((a,i)=>a===plan[i]));
    const editing=phase===2,checked=which>=0;
    const arrows=links.map((e,i)=>phase===1?+(base[i]<6):editing?plan[i]:0);
    const colors=links.map((e,i)=>arrows[i]?0:phase===3?stages[n].colors[i]:phase===0?base[i]:6);
    const stats=vertices.map((c,x)=>{
      const incident=links.flatMap((e,i)=>e.includes(x)?[i]:[]);
      const shaded=incident.filter(i=>colors[i]===6).length;
      const incoming=incident.filter(i=>arrows[i]&&links[i][2-arrows[i]]===x).length;
      const outgoing=incident.length-incoming-incident.filter(i=>colors[i]).length;
      const conflict=incident.some(i=>colors[i]===c);
      const exceeds=editing&&(shaded>1||outgoing>1||conflict||
        (c>6?outgoing>0||incoming>limit:incoming+outgoing>limit+1));
      return {incident,incoming,outgoing,conflict,exceeds};
    });
    const bad=stats.flatMap((s,x)=>(editing?s.exceeds:s.conflict)?[x]:[]);
    $("dlSteps").innerHTML=["初始染色","擦去前五种颜色","处理颜色 6","补全染色"].map((name,i)=>
      '<button data-dlstep="'+i+'" aria-pressed="'+(phase===i)+'"'+(i===3&&!checked?' disabled':'')+'>'+name+'</button>').join("");
    $("dlCases").innerHTML=phase<2?"":pairButton("dlturn",-1,"上一种")+
      '<span>'+(checked?"第 "+(which+1)+" 种，共 "+stages.length+" 种":"自选")+'</span>'+
      pairButton("dlturn",1,"下一种")+(editing?pairButton("dlreset",0,"恢复本组"):"");
    let svg='<svg viewBox="0 0 340 266" role="group" aria-label="顶点的颜色与边的颜色">'+
      '<defs><marker id="dlHead" markerWidth="10" markerHeight="10" refX="9" refY="5" orient="auto" markerUnits="userSpaceOnUse">'+
      '<path d="M0 0 L10 5 L0 10Z" fill="var(--ink)"/></marker></defs>';
    links.forEach(([x,y],i)=>{
      const a=arrows[i],c=colors[i],clash=c&&(c===vertices[x]||c===vertices[y]);
      if(a===2)[x,y]=[y,x];
      const [u,r]=coords[x],[w,s]=coords[y],d=Math.hypot(w-u,s-r),dx=(w-u)/d,dy=(s-r)/d;
      const name=x+(a?" → ":" — ")+y+(c?"　颜色 "+c:"");
      const path='M'+(u+22*dx)+' '+(r+22*dy)+' L'+(w-23*dx)+' '+(s-23*dy);
      svg+='<g'+(editing?' role="button" tabindex="0" data-dledge="'+i+'" aria-label="'+name+'"':'')+'>'+
        '<title>'+name+'</title><circle cx="'+((u+w)/2)+'" cy="'+((r+s)/2)+'" r="14" fill="transparent"/>'+
        '<path d="'+path+'" fill="none" stroke="transparent" stroke-width="26"/>'+
        '<path d="'+path+'" fill="none" stroke="'+(a?'var(--ink)':ink[c])+'" stroke-width="'+(c===6?5:2.5)+'"'+
        (a?' marker-end="url(#dlHead)"':'')+(clash?' stroke-dasharray="5 3"':'')+'/>';
      if(c)svg+='<g transform="translate('+((u+w)/2)+' '+((r+s)/2)+')"><rect x="-11" y="-11" width="22" height="22" rx="5" fill="'+ink[c]+'"/>'+
        '<text y="5" fill="white">'+c+'</text></g>';
      svg+='</g>';
    });
    coords.forEach(([u,r],x)=>{
      svg+='<g transform="translate('+u+' '+r+')" data-dlv="'+x+'" role="button" tabindex="0" aria-label="顶点 '+x+'　颜色 '+vertices[x]+'" aria-pressed="'+(x===v)+'">'+
        (x===v?'<circle r="22" fill="none" stroke="var(--accent)" stroke-width="2.5"/>':'')+
        '<circle r="16" stroke="var(--surface)" stroke-width="2" fill="'+ink[vertices[x]]+'"/>'+
        '<text y="5" fill="white">'+x+'</text>'+
        (bad.includes(x)?'<text x="22" y="-11" fill="var(--warn)">!</text>':'')+'</g>';
    });
    $("dlDiagram").innerHTML=svg+'</svg>';
    $("dlTable").innerHTML='<table><thead><tr><th>顶点</th><th>颜色</th><th>入度</th><th>出度</th></tr></thead><tbody>'+
      stats.map((s,x)=>'<tr class="'+(x===v?'picked ':'')+(bad.includes(x)?'wrong':'')+'"><td>'+
        pairButton("dlvertex",x,x+(bad.includes(x)?" !":""),x===v)+'</td><td>'+chip(vertices[x])+
        '</td><td>'+s.incoming+'</td><td>'+s.outgoing+'</td></tr>').join("")+'</tbody></table>';
    $("dlSelection").innerHTML='顶点 '+v+'　关联边 '+stats[v].incident.map(i=>{
      const [x,y]=links[i];
      return '<span>'+(arrows[i]?(arrows[i]===1?x+"→"+y:y+"→"+x):x+"–"+y+" "+chip(colors[i]))+'</span>';
    }).join(" ");
    $("dlLegend").textContent=["虚线标出与端点同色的边。","箭头表示暂未染色边的方向。",
      "箭头表示暂未染色边的方向。加粗的边染成颜色 6。","每条边与两个端点异色。"][phase];
    $("dlRule").innerHTML=editing?pairButton("dlrule",2,"按原规则",limit===2)+pairButton("dlrule",1,"降低上界",limit===1):"";
    $("dlStatus").textContent=(editing?"符合条件的选法 "+(limit===2?stages.length:0)+"　违反条件的顶点 ":"冲突顶点 ")+(bad.join("、")||"无");
    $("dlNote").textContent=editing?"选择一条边，依次切换为未染色的两种方向或颜色 6。顶点 1 和 3 的入度至多为 "+limit+
      "，出度为 0。其余各点的入度和出度之和至多为 "+(limit+1)+"。":"点选一个顶点，可以核对各条关联边。";
  }
  panel.onclick=e=>{
    const b=e.target.closest("button,[role=button]");if(!b||b.disabled)return;
    const [key,val]=Object.entries(b.dataset)[0],i=+val,restore=b===document.activeElement;
    if(key==="dlturn"||key==="dlreset"){
      n=(n+i+stages.length)%stages.length;plan=stages[n].arcs.slice();
    }else if(key==="dlstep")phase=i;
    else if(key==="dlrule")limit=i;
    else if(key==="dlv"||key==="dlvertex")v=i;
    else if(key==="dledge"){
      plan[i]=(plan[i]+1)%3;
      const j=stages.findIndex(s=>s.arcs.every((a,t)=>a===plan[t]));if(j>=0)n=j;
    }else return;
    draw();
    if(restore)panel.querySelector('[data-'+key+'="'+val+'"]')?.focus({preventScroll:true});
  };
  panel.onkeydown=e=>{
    if((e.key==="Enter"||e.key===" ")&&e.target.matches("g[role=button]")){
      e.preventDefault();e.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  };
  draw();
}

const splitSevenViews=new Map([
  ["text-6.2-splitseven",0],["text-6.2-splitcolors",2],["text-6.2-tightpath",1]
]);
function splitSevenPanel(){
  return '<figure class="viz" id="splitSevenPanel"><div class="vizBar" id="splitSevenPair"></div>'+
    '<div class="vizBar" id="splitSevenTurns"></div><div id="splitSevenBody">'+
    '<div><div id="splitSevenPlot"></div><div id="splitSevenInfo" aria-live="polite"></div></div>'+
    '<div id="splitSevenMatrix"></div></div><div class="vizBar" id="splitSevenKeys"></div>'+
    '<figcaption>点选矩阵中有边的位置，可改选删去的边。虚线标出删去的边，表中用 × 表示。'+
    '数字表示边的颜色，空格表示两点不相邻。点选颜色编号，查看对应的匹配。</figcaption></figure>';
}
function initSplitSeven(id){
  const nodes=[7,8,0,1,2,3,4,5,6],colors=[1,2,3,4,5,6,7];
  const ink=["var(--minor)","#05665f","#b33f21","#3349ac","#853897","#8b5d05","#106b90","#a82b64"];
  const name=i=>i<7?String(i):i===7?"x":"y",link=e=>e.map(name).join("");
  const chip=i=>'<b style="--pen:'+ink[i]+'">'+(i||"×")+'</b>';
  let side=splitSevenViews.get(id),deleted=0,selected=0;
  function draw(){
    const {degree,edges,rows}=db.splitSeven[side],row=rows[deleted],pair=edges[deleted];
    const missing=x=>colors.filter(c=>!edges.some((e,i)=>row[i]===c&&e.includes(x)));
    $("splitSevenPair").innerHTML='<strong>顶点 x 与 y 的度</strong>'+db.splitSeven.map(({degree:d},i)=>
      pairButton("sspair",i,"("+d[7]+", "+d[8]+")",side===i)).join("");
    $("splitSevenTurns").innerHTML=pairButton("ssturn",-1,"前一条")+
      '<span>删去的边 <strong>'+link(pair)+'</strong>　'+(deleted+1)+' / 29</span>'+
      pairButton("ssturn",1,"后一条")+pairButton("ssreset",1,"恢复");
    const pos=[[23,122],[45,187],[104,232],[190,248],[276,232],[335,187],[357,122],
      [48+side*29,34],[251+side*18,34]];
    const edge=(e,i)=>{
      const c=row[i];
      if(c&&(selected?c!==selected:i>=8))return "";
      const [[x,y],[u,v]]=e.map(z=>pos[z]);
      return '<line x1="'+x+'" y1="'+y+'" x2="'+u+'" y2="'+v+'" stroke="'+ink[c]+'" '+
        (c?'stroke-width="4"':'stroke-width="2.5" stroke-dasharray="6 6"')+'/>';
    };
    const dots=pos.map(([x,y],i)=>'<g transform="translate('+x+','+y+')"><circle r="18" '+
      'stroke="'+(pair.includes(i)?"var(--ink)":"var(--minor)")+'" fill="var(--surface)" '+
      'stroke-width="'+(pair.includes(i)?3:1)+'"/><text y="7" fill="currentColor">'+name(i)+'</text></g>');
    $("splitSevenPlot").innerHTML='<svg viewBox="0 0 380 274" role="img" aria-label="删去 '+link(pair)+
      '" text-anchor="middle" font-size="21" font-weight="600">'+edges.map(edge).join("")+dots.join("")+'</svg>'+
      (selected?'<strong>颜色类 '+chip(selected)+'　'+edges.filter((e,i)=>row[i]===selected).map(link).join("、")+
        '</strong>':'编号为 0 至 6 的七个顶点两两相邻。<br>图中只画出与 x 或 y 关联的边和删去的边。');
    $("splitSevenInfo").innerHTML='两端的度数之和　'+pair.map(x=>degree[x]).join(" + ")+' = '+
      (degree[pair[0]]+degree[pair[1]])+'<br>缺少的颜色'+pair.map(x=>'<span>'+name(x)+'　'+
        missing(x).map(chip).join("")+'</span>').join("");
    function cell(x,y){
      const i=x===y?-1:edges.findIndex(e=>e.includes(x)&&e.includes(y));
      if(i===-1)return "<td></td>";
      const c=row[i];
      return '<td><button data-ssedge="'+i+'" aria-pressed="'+(i===deleted)+'" aria-label="'+
        link(edges[i])+' '+(c?"边色 "+c:"已删去")+'"'+(selected&&c&&c!==selected?' class="ssFade"':'')+'>'+
        chip(c)+'</button></td>';
    }
    $("splitSevenMatrix").innerHTML='<table><thead><tr><th></th>'+nodes.map(x=>'<th>'+name(x)+'</th>').join("")+
      '</tr></thead><tbody>'+nodes.map(x=>'<tr><th>'+name(x)+'</th>'+nodes.map(y=>cell(x,y)).join("")+
        '</tr>').join("")+'</tbody></table>每种颜色恰好染 4 条边。';
    $("splitSevenKeys").innerHTML=pairButton("ssink",0,"全部颜色",!selected)+
      colors.map(i=>pairButton("ssink",i,chip(i),i===selected)).join("");
  }
  $("splitSevenPanel").addEventListener("click",ev=>{
    const button=ev.target.closest("button");
    if(!button)return;
    const {sspair,ssturn,ssedge,ssink,ssreset}=button.dataset;
    if(sspair!==undefined)side=Number(sspair);
    if(ssturn!==undefined)deleted=(deleted+Number(ssturn)+29)%29;
    if(ssedge!==undefined)deleted=Number(ssedge);
    if(ssink!==undefined)selected=Number(ssink);
    if(ssreset){side=splitSevenViews.get(id);deleted=0;selected=0;}
    const keyboard=ev.detail===0,x=button.parentElement.cellIndex;
    draw();
    if(keyboard){
      const [attr,val]=Object.entries(button.dataset)[0];
      const choices=Array.from($("splitSevenPanel").querySelectorAll('[data-'+attr+'="'+val+'"]'));
      const next=choices.find(el=>el.parentElement.cellIndex===x);
      if(next)next.focus({preventScroll:true});
    }
  });
  draw();
}

const sixMapViews=new Map([
  ["text-6.2-sixdrawing",0],["text-6.2-sixdeletion",1],["text-6.2-sixfew",1],
  ["text-6.2-sixtwentyfour",0],["text-6.2-sixquestion",0]
]);
function sixMapPanel(){
  return '<figure id="sixMapPanel" class="viz"><div class="vizBar" id="smGraphs"></div>'+
    '<div id="smSummary"></div><div id="smContent"><div><div id="smPlot"></div>'+
    '<div id="smStatus" aria-live="polite"></div></div><div><div class="vizBar" id="smMode"></div>'+
    '<div id="smEdges"></div><div id="smKeys" class="vizBar"></div></div></div>'+
    '<figcaption id="smCaption"></figcaption></figure>';
}
function initSixMap(id){
  let deleted=sixMapViews.get(id),pick=deleted?1:0,mode=0,pen=0;
  const points=db.sixMap.points,colors=["","#00706b","#ac3f21","#3a4ab3","#8e3887","#8b5a03","#056b9b"];
  const array=[1,2,3,4,5,6],chip=c=>'<b style="--swatch:'+colors[c]+'">'+c+'</b>';
  function draw(){
    const {edges,common,ink,number}=db.sixMap.rows[deleted],i=pick-deleted;
    const pair=edges[i],thirds=common[i],key=pair.join("");
    $("smGraphs").innerHTML=pairButton("smgraph",0,"原图",!deleted)+pairButton("smgraph",1,"删去边 01",!!deleted);
    $("smSummary").innerHTML='<span>边数 <strong>'+edges.length+'</strong></span>'+
      '<span>属于至少两个三角形的边数 <strong>'+number+'</strong></span>';
    $("smMode").innerHTML=pairButton("smmode",0,"查看三角形",!mode)+pairButton("smmode",1,"查看边染色",!!mode);
    const line=([x,y],j)=>{
      const [[a,b],[c,d]]=[points[x],points[y]];
      const side=(pair.includes(x)&&thirds.includes(y))||(pair.includes(y)&&thirds.includes(x));
      const active=mode?(!pen||ink[j]===pen):side||j===i;
      const color=mode?colors[ink[j]]:j===i?"var(--warn)":side?"var(--accent)":"var(--minor)";
      const seg='x1="'+a+'" y1="'+b+'" x2="'+c+'" y2="'+d+'"';
      return '<g data-smline="'+(j+deleted)+'"><title>'+x+y+'</title><line '+seg+' stroke="'+color+
        '" stroke-width="'+(i===j?6:active?3.5:1.6)+'" opacity="'+(active?1:(mode?0.13:0.33))+'"/>'+
        '<line '+seg+' stroke="transparent" stroke-width="16"/></g>';
    };
    const dot=([a,b],v)=>{
      const tip=pair.includes(v),extra=!mode&&thirds.includes(v);
      return '<g transform="translate('+a+','+b+')"><circle r="12.5" stroke-width="'+(tip||extra?2.7:1.1)+
        '" stroke="'+(extra?"var(--accent)":tip?"var(--warn)":"var(--minor)")+'" fill="'+
        (tip?"var(--gold)":extra?"var(--tint)":"var(--surface)")+'"/><text y="6.1">'+v+'</text></g>';
    };
    $("smPlot").innerHTML='<svg viewBox="-6 -11 380 343" role="img" aria-label="选中的边 '+key+
      '" text-anchor="middle" font-size="17" font-weight="650">'+edges.map(line).join("")+points.map(dot).join("")+'</svg>';
    $("smStatus").innerHTML='<strong>边 '+key+'</strong>　'+(mode?'边色 '+chip(ink[i])+
      '<br>最大度 6　边色数 6':'公共邻点 '+thirds.join("、")+
      '<br>所在的三角形　'+thirds.map(t=>key+t).join("、"));
    $("smEdges").innerHTML=edges.map((e,j)=>pairButton("smedge",j+deleted,e.join("")+
      (mode?chip(ink[j]):'<span>'+common[j].length+'</span>'),j===i)).join("");
    $("smKeys").innerHTML=mode?pairButton("smink",0,"全部颜色",pen===0)+
      array.map(c=>pairButton("smink",c,chip(c),c===pen)).join(""):"边　所在的三角形数";
    $("smCaption").textContent=(mode?"表中列出各条边的颜色编号。同一颜色的各条边构成一个匹配。":
      "点选图中的一条边或表格中的一格。粗线标出所选的边和与它组成三角形的边。")+
      (deleted?"删边后有四条边分别只属于一个三角形。":"每条边至少属于两个三角形，仍能用六种颜色给边染色。");
  }
  $("sixMapPanel").addEventListener("click",ev=>{
    const target=ev.target.closest("button,[data-smline]");
    if(!target)return;
    const {smgraph,smmode,smedge,smline,smink}=target.dataset;
    if(smgraph!==undefined){
      deleted=Number(smgraph);
      if(deleted&&!pick){pick=1;pen=0;}
    }
    if(smmode!==undefined){mode=Number(smmode);pen=0;}
    const ink=db.sixMap.rows[deleted].ink;
    if(smink!==undefined){pen=Number(smink);if(pen)pick=ink.indexOf(pen)+deleted;}
    if(smedge!==undefined||smline!==undefined){
      pick=Number(smedge??smline);
      if(pen&&pen!==ink[pick-deleted])pen=0;
    }
    draw();
    if(ev.detail===0){
      const [k,v]=Object.entries(target.dataset)[0];
      $("sixMapPanel").querySelector('button[data-'+k+'="'+v+'"]')?.focus({preventScroll:true});
    }
  });
  draw();
}

const shortPlaneViews=new Map([
  ["text-3.1-shortleast",10],["text-3.1-shortmerge",5],["text-3.1-shortframe",6],
  ["text-3.1-shortcut",7],["text-3.1-shortcircle",5],["text-3.1-shortminor",7],
  ["text-3.1-shortcheck",8],["text-3.1-shortcases",9],["text-3.1-shorttable",10],
  ["text-3.1-shorttait",10],["text-3.1-figure37",10]
]);
function shortPlanePanel(){
  return '<figure class="viz" id="shortPlanePanel"><div id="splN" class="vizBar"></div>'+
    '<div id="splCount"></div><div id="splGrid"><div><div id="splDrawing"></div>'+
    '<div id="splMoves"></div></div><div><div id="splWhy" aria-live="polite"></div>'+
    '<div id="splChoices"></div><div class="vizBar" id="splNav"></div></div></div>'+
    '<figcaption id="splHelp"></figcaption></figure>';
}
function initShortPlane(id){
  let n=shortPlaneViews.get(id),path=[],pair=0;
  const eq=([a,b],[u,v])=>(a===u&&b===v)||(a===v&&b===u),str=e=>e.join("–");
  function sample(q,key){
    if(q[key])return [];
    if(q.next)for(let i=0;i<q.next.length;i++){
      const p=sample(q.next[i],key);
      if(p)return [i,...p];
    }
    return null;
  }
  function root(){return db.shortPlane[n-5];}
  function draw(){
    const row=root(),[tests,[yes,no]]=row.counts,edges=row.frame.slice(),added=[];
    let q=row.start;
    path.forEach(i=>{const e=q.edges[i];added.push(e);edges.push(e);q=q.next[i];});
    $("splN").innerHTML='顶点数 '+db.shortPlane.map(r=>pairButton("spln",r.n,r.n,n===r.n)).join("");
    $("splCount").innerHTML='<span>分类次数 <b>'+tests+'</b></span><span>找到 Hamilton 圈 <b>'+yes+
      '</b></span><span>含 K₃,₃ 小图 <b>'+no+'</b></span>';
    const group=x=>q.cut?(q.cut.includes(x)?-1:q.left.includes(x)?0:3):
      q.parts?q.parts.flat().findIndex(p=>p.includes(x)):0;
    let selected=[],mark=[],why="",choices="",note="",sign=x=>'{'+x.join(", ")+'}';
    if(q.cut){
      why='暂时删去的顶点 <b>'+q.cut.join("、")+'</b><div class="splSides"><strong>第一组 '+sign(q.left)+
        '</strong><em>第二组 '+sign(q.right)+'</em></div>这两组之间至少有一条边。';
      choices='<div>两组之间可能的边</div><div class="vizBar">'+
        q.edges.map((e,i)=>pairButton("spledge",i,str(e))).join("")+'</div>';
      note="选取一条边，继续分类。灰色顶点只在本次分类中删去。各分支可能重合。";
    }else if(q.tour){
      mark=q.tour.slice(1).map((v,i)=>[q.tour[i],v]);
      why='<strong>找到 Hamilton 圈</strong><div class="splWalk">'+q.tour.join(" → ")+'</div>';
      note="加粗的边构成经过全部顶点的圈。";
    }else{
      const [a,b]=q.parts;
      const links=a.flatMap(t=>b.map(u=>edges.find(([v,w])=>
        (t.includes(v)&&u.includes(w))||(t.includes(w)&&u.includes(v)))));
      selected=links[pair];
      mark=edges.filter(([x,y])=>group(x)>=0&&group(x)===group(y));
      why='<strong>含 K₃,₃ 小图</strong><div>将每个连通子图收缩为一点。<br>当前情形与平面性矛盾。</div>';
      choices='<div class="splMatrix"><span></span>'+b.map((t,i)=>'<em>B'+(i+1)+'<br>'+sign(t)+'</em>').join("")+
        a.map((t,i)=>'<strong>A'+(i+1)+'<br>'+sign(t)+'</strong>'+b.map((u,j)=>
          pairButton("splpair",3*i+j,str(links[3*i+j]),pair===3*i+j)).join("")).join("")+'</div>'+
        '原图中对应的边 <b>'+str(selected)+'</b>';
      note="从两组中各取一个连通子图，查看其间的一条边。粗线连接同一子图中的顶点，虚线表示所选的边。";
    }
    const points=Array.from({length:n},(_,i)=>{
      const a=2*Math.PI*i/n;
      return [160+131*Math.sin(a),160-131*Math.cos(a)];
    });
    const line=([x,y],cl)=>'<line class="'+cl+'" x1="'+points[x][0]+'" y1="'+points[x][1]+
      '" x2="'+points[y][0]+'" y2="'+points[y][1]+'"/>';
    const shade=i=>group(i)<0?"dim":group(i)<3?"first":"second";
    $("splDrawing").innerHTML='<svg role="img" aria-label="已知的边" viewBox="0 0 320 320">'+
      edges.map(e=>line(e,q.cut&&e.some(v=>q.cut.includes(v))?"muted":"base")).join("")+
      (q.cut?added.map(e=>line(e,"new")).join(""):"")+mark.map(e=>line(e,"bold "+shade(e[0]))).join("")+
      (selected.length?line(selected,"picked"):"")+
      points.map(([x,y],i)=>'<g transform="translate('+x+','+y+')" class="'+shade(i)+'">'+
        '<circle r="15"/><text y="5">'+i+'</text></g>').join("")+'</svg>';
    $("splMoves").innerHTML=added.length?'所加的边　'+added.map(str).join("、"):'已知的边　'+edges.length;
    $("splWhy").innerHTML=why;
    $("splChoices").innerHTML=choices;
    $("splNav").innerHTML=(path.length?pairButton("splback",1,"退一步")+pairButton("splreset",1,"从头开始"):"")+
      (q.tour?"":pairButton("splshow","tour","举例 · Hamilton 圈"))+
      (no&&!q.parts?pairButton("splshow","parts","举例 · K₃,₃"):"");
    $("splHelp").textContent="图中只画出当前已知的边。"+note;
  }
  $("shortPlanePanel").addEventListener("click",ev=>{
    const button=ev.target.closest("button");
    if(!button)return;
    const d=button.dataset;
    pair=0;
    if(d.spln){n=Number(d.spln);path=[];}
    else if(d.spledge!==undefined)path.push(Number(d.spledge));
    else if(d.splpair!==undefined)pair=Number(d.splpair);
    else if(d.splshow)path=sample(root().start,d.splshow);
    else if(d.splback)path.pop();
    else if(d.splreset)path=[];
    draw();
  });
  if(id.endsWith("shortminor"))path=sample(root().start,"parts");
  if(id.endsWith("shortcircle"))path=sample(root().start,"tour");
  draw();
}

const bandsViews=new Map([
  ["text-4.7-table42",9],["text-4.7-levelproject",9],["text-4.7-levelmatch",9],
  ["text-4.7-levelposes",9],["text-4.7-levelcompare",10],["text-4.7-levelnine",9],
  ["text-4.7-leveltwonine",9],["text-4.7-levelten",10],["text-4.7-levelsix",10],
  ["text-4.7-leveljoin",9],["text-4.7-levelsquare",10],
  ["text-4.7-levelsteps",11],["text-4.7-levelparts",11],["text-4.7-levelpairs",11],
  ["text-4.7-leveleleven",11],["text-4.7-leveltwentytwo",11],["text-4.7-leveltwelve",11],
  ["text-4.7-leveldozen",12],["text-4.7-levelsixty",12],["text-4.7-levelthirteen",12],
  ["text-4.7-levelboard",13],["text-4.7-leveldigits",13],["text-4.7-levelcollect",13],
  ["text-4.7-levelgroup",13],["text-4.7-levelboth",13],["text-4.7-levelrest",13],
  ["text-4.7-level213",13],["text-4.7-levelfourteenbound",13]
]);
function bandsPanel(){
  return '<figure class="viz" id="bandsPanel"><div id="bdSize" class="vizBar"></div>'+
    '<div id="bdChoice" class="vizBar"></div><div id="bdFits" class="vizBar"></div>'+
    '<div id="bdLayout"><div><div id="bdPlot"></div><div id="bdFocus" aria-live="polite"></div></div>'+
    '<div><div id="bdList"></div><div id="bdMotion"></div></div></div>'+
    '<div class="vizBar" id="bdStep"></div><figcaption id="bdHelp"></figcaption></figure>';
}
function initBands(id){
  let row,yi,xi,chosen,solo=false;
  const dims=d=>d.w+" × "+d.h;
  function selectPair(p){
    yi=p.rows;xi=p.cols;chosen=0;solo=false;
  }
  function chooseForm(i){
    selectPair(row.pairs.find(q=>q.form===i&&!q.swap&&!q.lr&&!q.ud)||row.pairs.find(q=>q.form===i));
  }
  function setOrder(n){
    row=db.bands.find(v=>v.n===n);
    chooseForm(0);
  }
  function plot(y,tiles,linear){
    const u=308/Math.max(y.w,y.h),w=u*y.w,h=u*y.h,m=(340-w)/2,b=14;
    const groups=tiles.map(([s,x,t],i)=>{
      const cx=linear?(i+.5)*308/row.n:m+u*x,cy=b+u*t,d=u*s;
      const tag='<g role="button" tabindex="0" aria-label="边长 '+s+'" aria-pressed="'+(s===chosen)+
        '" data-bdtile="'+s+'">';
      if(linear){
        const c=cx+16,r=308/row.n;
        return tag+'<rect class="bdPad" x="'+(c-r/2)+'" y="0" width="'+r+'" height="'+(h+40)+'"/>'+
          '<path d="M'+c+' '+cy+'v'+d+'m-5 0h10M'+(c-5)+' '+cy+'h10"/>'+
          '<text x="'+c+'" y="'+(b+h+21)+'" font-size="13">'+s+'</text></g>';
      }
      return tag+'<rect x="'+cx+'" y="'+cy+'" width="'+d+'" height="'+d+'"/>'+
        (d>15?'<text x="'+(cx+d/2)+'" y="'+(cy+d/2+4)+'" font-size="'+Math.min(16,d*.48)+'">'+s+'</text>':"")+'</g>';
    });
    const axes=linear?'<path class="bdAxis" d="M12 '+b+'h316M12 '+(b+h)+'h316"/>':"";
    return '<svg viewBox="0 0 340 '+(h+(linear?58:28))+'" aria-label="'+
      (linear?'纵坐标表':'完整剖分')+'">'+axes+groups.join("")+'</svg>';
  }
  function draw(){
    const active=row.pairs.find(p=>p.rows===yi&&p.cols===xi);
    const matches=row.pairs.filter(p=>p.rows===yi);
    const y=row.profiles[yi],linear=solo||!active;
    const xs=new Map(active?row.profiles[xi].lines.map(([left,s])=>[s,left]):[]);
    const tiles=y.lines.map(([top,s])=>[s,xs.get(s),top]).sort((a,b)=>b[0]-a[0]);
    if(!tiles.some(t=>t[0]===chosen))chosen=tiles[0][0];
    const [s,x,t]=tiles.find(v=>v[0]===chosen);
    $("bdSize").innerHTML=db.bands.map(q=>pairButton("bdn",q.n,q.n+" 阶",row.n===q.n)).join("")+
      '<label>相似类 <select id="bdForm">'+(!active?'<option value="">—</option>':'')+
        row.forms.map((v,i)=>'<option value="'+i+'"'+(active&&active.form===i?' selected':'')+'>'+
          (i+1)+'　'+dims(v)+(row.n===13?(i<213?'　简单':'　复合'):'')+'</option>').join("")+'</select></label>';
    if($("bdChoice").dataset.order!==String(row.n)){
      $("bdChoice").dataset.order=row.n;
      $("bdChoice").innerHTML='<label>纵坐标表 <select id="bdY">'+row.profiles.map((v,i)=>
        '<option value="'+i+'">'+(i+1)+'　'+dims(v)+'</option>').join("")+'</select></label>'+
        '<span>横坐标表</span><span class="vizBar" id="bdHorizontal"></span>';
    }
    $("bdY").value=String(yi);
    $("bdHorizontal").innerHTML=matches.length?matches.map(p=>pairButton("bdx",p.cols,p.cols+1,xi===p.cols)).join(""):'—';
    $("bdFits").innerHTML=active?pairButton("bdmode",0,"完整剖分",!linear)+pairButton("bdmode",1,"只看纵坐标",linear):
      '没有相配的横坐标表。';
    $("bdPlot").innerHTML=plot(y,tiles,linear);
    $("bdFocus").innerHTML='边长 <strong>'+s+'</strong>　'+(linear?'上边 '+t+'　下边 '+(t+s):'左上角 ('+x+', '+t+')')+
      '<br>外框 '+dims(y);
    const head=linear?["边长","上边","下边"]:["边长","左边","上边","右边","下边"];
    $("bdList").innerHTML='<div class="bdLine">'+head.map(v=>'<span>'+v+'</span>').join("")+'</div>'+
      tiles.map(([w,a,b])=>pairButton("bdline",w,(linear?[w,b,b+w]:[w,a,b,a+w,b+w]).map(v=>'<span>'+v+'</span>').join(""),w===s)).join("");
    if(active){
      const f=row.forms[active.form],moves=[active.swap&&"交换坐标",active.lr&&"左右反射",active.ud&&"上下反射"].filter(Boolean);
      $("bdMotion").innerHTML=linear?'':(moves.length?moves.join(" → ")+'<br>':'与代表相同　')+dims(f)+
        (row.n===9?' · 图 4.'+(active.form?'31':'29'):'');
      $("bdStep").innerHTML=pairButton("bdstep",-1,"上一个")+'相容的配对 '+(row.pairs.indexOf(active)+1)+
        ' / '+row.pairs.length+pairButton("bdstep",1,"下一个")+pairButton("bdreset",1,"还原");
    }else{
      $("bdMotion").textContent="";
      $("bdStep").innerHTML=pairButton("bdreset",1,"还原");
    }
    $("bdHelp").textContent=linear?'竖线表示小正方形从上边到下边的区间。横向间距仅为便于阅读。':
      '选一张纵坐标表，再选一张相配的横坐标表。点选小正方形或表中的一行，查看它的坐标。外框的左上角为原点，向右、向下为正方向。';
    if(row.n===13)$("bdHelp").textContent+="前 213 个代表是简单的，后 4 个代表是复合的。";
  }
  const panel=$("bandsPanel");
  panel.addEventListener("change",ev=>{
    const i=Number(ev.target.value);
    if(ev.target.id==="bdForm")chooseForm(i);
    else if(ev.target.id==="bdY"){
      yi=i;const p=row.pairs.find(t=>t.rows===i);
      xi=p?p.cols:-1;chosen=0;solo=false;
    }else return;
    const key=ev.target.id;
    draw();$(key).focus({preventScroll:true});
  });
  panel.addEventListener("keydown",ev=>{
    const g=ev.target.closest("[data-bdtile]");
    if(g&&(ev.key==="Enter"||ev.key===" ")){ev.preventDefault();g.dispatchEvent(new MouseEvent("click",{bubbles:true}));}
  });
  panel.addEventListener("click",ev=>{
    const el=ev.target.closest("button,[data-bdtile]");
    if(!el)return;
    const d=el.dataset;
    if(d.bdn)setOrder(Number(d.bdn));
    else if(d.bdx!==undefined){xi=Number(d.bdx);solo=false;}
    else if(d.bdline||d.bdtile)chosen=Number(d.bdline||d.bdtile);
    else if(d.bdmode!==undefined)solo=Boolean(Number(d.bdmode));
    else if(d.bdreset)setOrder(row.n);
    else if(d.bdstep){
      const all=row.pairs,pos=all.findIndex(p=>p.rows===yi&&p.cols===xi);
      selectPair(all[(pos+Number(d.bdstep)+all.length)%all.length]);
    }
    const key=Object.keys(d)[0],was=el===document.activeElement;
    draw();
    if(was)panel.querySelector('[data-'+key+'="'+d[key]+'"]')?.focus({preventScroll:true});
  });
  setOrder(bandsViews.get(id));
  if(id.endsWith("levelproject"))solo=true;
  draw();
}

const twinViews=new Map([
  ["text-4.7-levelsame",0],["text-4.7-levelboxes",1],["text-4.7-levelcut",1]
]);
function twinPanel(){
  return '<figure class="viz" id="twinPanel"><div id="twTabs" class="vizBar"></div>'+
    '<div id="twChoices" class="vizBar"></div><div id="twPages"></div>'+
    '<div id="twRead" aria-live="polite"></div><figcaption id="twHelp"></figcaption></figure>';
}
function initTwin(id){
  const panel=$("twinPanel"),forms=db.bands.find(r=>r.n===12).forms;
  const pair=[forms[10],forms[11]],example=forms[1];
  const sides=pair.map(f=>f.tiles.map(t=>t[2]).sort((a,b)=>a-b));
  const common=sides[0].filter(s=>sides[1].includes(s));
  const boxes=[];
  for(const [l,t,s] of example.tiles)for(const [x,y,d] of example.tiles){
    const r=x+d,b=y+d;
    if(s===d||x<l||y<t||l+s>r||t+s>b)continue;
    if(example.tiles.some(([i,j,k])=>i===l&&j+k===b)&&example.tiles.some(([i,j,k])=>j===t&&i+k===r))
      boxes.push([l,t,r,b]);
  }
  boxes.sort(([l,t,r,b],[i,j,u,v])=>b-v||t-j||r-u||l-i);
  let mode=twinViews.get(id),size=3,box=0;
  function label(x,y,s,f){
    return '<text x="'+x+'" y="'+y+'" font-size="'+f+'">'+s+'</text>';
  }
  function page(f,i){
    const tags=f.tiles.map(([x,y,s])=>{
      const a=x+s/2,b=y+s/2,hit=s===size;
      return '<g data-twtile="'+s+'" tabindex="0" role="button" aria-label="边长 '+s+'" aria-pressed="'+hit+'">'+
        '<rect x="'+x+'" y="'+y+'" width="'+s+'" height="'+s+'"/>'+
        (s>6?label(a,b,s,Math.min(8.3,s*.48)):'')+'</g>';
    });
    const t=f.tiles.find(e=>e[2]===size);
    const ring=t&&size<10?'<circle class="twRing" cx="'+(t[0]+size/2)+'" cy="'+(t[1]+size/2)+'" r="6"/>':'';
    return '<div data-twpage="'+i+'"><b>第'+(i?'二':'一')+'种剖分</b>　'+f.w+' × '+f.h+
      '<svg viewBox="-2 -2 166 146" class="twGrid">'+tags.join("")+ring+'</svg>'+
      '<div class="twSizes">'+sides[i].map(s=>pairButton("twsize",s,s,size===s)).join("")+'</div>'+
      '<div class="twNote">最小边长 '+sides[i][0]+(t?'　左上角 ('+t[0]+', '+t[1]+')':'')+'</div></div>';
  }
  function bounds(){
    const [l,t,r,b]=boxes[box],f=example,all=l===0&&t===0&&r===f.w&&b===f.h;
    const cuts=([x,y,s])=>x<r&&l<x+s&&y<b&&t<y+s&&!(l<=x&&x+s<=r&&t<=y&&y+s<=b);
    const crossed=f.tiles.find(cuts);
    const tiles=f.tiles.map(([x,y,s])=>'<rect x="'+x+'" y="'+y+'" width="'+s+'" height="'+s+
      '" class="'+(cuts([x,y,s])?"twCut":l<=x&&x+s<=r&&t<=y&&y+s<=b?"twIn":"twOut")+'"/>').join("");
    const marks=f.tiles.map(([x,y,s])=>s>2?label(x+s/2,y+s/2,s,4.7):"").join("");
    const line='<rect class="twBox" x="'+l+'" y="'+t+'" width="'+(r-l)+'" height="'+(b-t)+'"/>';
    const dots=[[l,t],[r,t],[r,b],[l,b]].map(([x,y])=>'<circle cx="'+x+'" cy="'+y+'" r="1.24"/>').join("");
    const sub=all?'整个外框':'左上角 ('+l+', '+t+')　右下角 ('+r+', '+b+')';
    const detail='<svg class="twZoom" viewBox="25 34 26 23">'+tiles+line+
      label(38,46,12,1.55)+label(31.5,40.5,1,.7)+
      '<path class="twDim" d="M32 53.4H44M32 53v.8M44 53v.8"/>'+label(38,54.7,12,1.4)+
      (crossed?'<path class="twCross" d="M32 '+b+'H44"/>'+label(38,b-2.8,"y = "+b,1.5):"")+'</svg>';
    $("twChoices").innerHTML=boxes.map(([x,y,a,c],i)=>pairButton("twbox",i,(a-x)+" × "+(c-y),i===box)).join("");
    $("twPages").innerHTML='<div><b>'+f.w+' × '+f.h+'</b><svg class="twMain" viewBox="-3 -3 105 102">'+
      tiles+marks+line+dots+'</svg><div class="twNote">'+sub+'</div></div><div><b>局部放大</b>'+detail+
      '<div class="twNote">左上角 (32, 40)　边长 12</div></div>';
    $("twRead").textContent=crossed?'四个角都重合。矩形的下边穿过边长为 '+crossed[2]+' 的小正方形。':
      '没有小正方形被截断。';
    $("twHelp").textContent='虚线标出所选矩形。外框左上角为原点，向右、向下为正方向。';
  }
  function draw(){
    $("twTabs").innerHTML=pairButton("twtab",0,"相同外框",!mode)+pairButton("twtab",1,"四角与边界",!!mode);
    if(mode){bounds();return;}
    $("twChoices").innerHTML='两种剖分共有的边长　'+common.map(s=>pairButton("twboth",s,s,size===s)).join("");
    $("twPages").innerHTML=pair.map(page).join("");
    $("twRead").textContent=(common.includes(size)?'两种剖分都有':'只有第'+(sides[0].includes(size)?'一':'二')+
      '种剖分有')+'边长为 '+size+' 的小正方形。';
    $("twHelp").textContent='点选一个小正方形或它的边长，查看另一种剖分中是否也有这个边长。';
  }
  panel.addEventListener("keydown",e=>{
    const g=e.target.closest("[data-twtile]");
    if(g&&(e.key==="Enter"||e.key===" ")){e.preventDefault();g.dispatchEvent(new MouseEvent("click",{bubbles:true}));}
  });
  panel.addEventListener("click",e=>{
    const g=e.target.closest("button,[data-twtile]");
    if(!g)return;
    const key=Object.keys(g.dataset)[0],i=Number(g.dataset[key]),p=g.closest("[data-twpage]");
    if(key==="twtab")mode=i;
    else if(key==="twbox")box=i;
    else size=i;
    const from=p?'[data-twpage="'+p.dataset.twpage+'"] ':'';
    draw();
    panel.querySelector(from+'[data-'+key+'="'+i+'"]')?.focus({preventScroll:true});
  });
  draw();
}

const squareViews=new Map([
  ["text-4.7-table43",21],["text-4.7-squarelower",31],["text-4.7-squarefirst",22],
  ["text-4.7-squarelater",27],["text-4.7-squarepair",0],["text-4.7-squaremoment",0],
  ["text-4.7-squaregallery",25],["text-4.7-framefirst",13],["text-4.7-framelater",16],
  ["text-4.7-framelower",18],["text-4.7-framemotion",13],["text-4.7-framecover",14],
  ["text-4.7-frameclasses",15],["text-4.7-framebatch",17],["text-4.7-frametests",18]
]);
function squarePanel(id){
  const rows=id.includes("-frame")?db.frameCases:db.squareCases;
  return '<figure id="squarePanel" class="viz"><div id="sqTabs" class="vizBar"></div>'+
    '<div id="sqNav"><div class="vizBar"><label>阶 <select id="sqOrder">'+
    rows.map(r=>'<option>'+r.n+'</option>').join("")+'</select></label>'+
    '<label>序号 <input type="number" inputmode="numeric" min="1" id="sqIndex"></label>'+
    '<span id="sqCount"></span></div><div id="sqSteps" class="vizBar"></div></div>'+
    '<div id="sqHead" aria-live="polite"></div><div id="sqPlots"></div>'+
    '<div id="sqPick" class="vizBar"></div><div class="vizBar"><button id="sqZoom"></button></div>'+
    '<figcaption id="sqNote"></figcaption></figure>';
}
const tileLayouts=(()=>{
  const keys="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
  const extras=n=>n===18?4:n===17?1:0;
  const stride=n=>n>18?2*(n+1):2*(n+2)+extras(n);
  const number=r=>r.data.length/stride(r.n);
  function layout(row,k){
    const n=row.n,offset=k*stride(n),rect=n<=18;
    let high=0;
    for(let j=extras(n)-1;j>=0;j--)high=high*64+keys.indexOf(row.data[offset+2*(n+2)+j]);
    const value=j=>{
      const i=offset+2*j,upper=j<2?((high>>(2*j))&3):((high>>(2+j))&1);
      return keys.indexOf(row.data[i])*64+keys.indexOf(row.data[i+1])+4096*upper;
    };
    const w=value(0),h=rect?value(1):w,tiles=[],edge=[[0,0],[w,h]];
    let sum=0;
    for(let j=1;j<=n;j++){
      const s=value(rect?j+1:j);
      let i=0;
      for(let b=1;b<edge.length;b++)if(edge[b][1]<edge[i][1])i=b;
      const [x,y]=edge[i],m=s*((2*x+s-w)**2+(2*y+s-h)**2);
      sum+=m;
      tiles.push({x,y,s,m});
      edge[i][1]+=s;
      if(x+s<edge[i+1][0])edge.splice(i+1,0,[x+s,y]);
      else if(edge[i+1][1]===y+s)edge.splice(i+1,1);
      if(i&&edge[i-1][1]===y+s)edge.splice(i,1);
    }
    return {k,w,h,tiles,sum,factor:1};
  }
  return {layout,number};
})();
function initSquare(id){
  const panel=$("squarePanel"),order=$("sqOrder"),index=$("sqIndex");
  const rectangular=id.includes("-frame"),rows=rectangular?db.frameCases:db.squareCases;
  const {layout,number}=tileLayouts;
  const sides=db.squareCases.find(r=>r.n===25);
  const pair=[layout(sides,114),layout(sides,124)];
  const moved=new Set(pair[0].tiles.filter(t=>!pair[1].tiles.some(u=>u.s===t.s&&u.x===t.x&&u.y===t.y)).map(t=>t.s));
  const start=squareViews.get(id);
  let row=rows.find(r=>r.n===(start||25)),k=start?0:114,compare=!start;
  let size=compare?135:0,zoom=false;
  let motion=[true,false,false,false];
  function transform(f){
    const [swap,lr,ud,twice]=motion,factor=twice?2:1;
    const w=factor*(swap?f.h:f.w),h=factor*(swap?f.w:f.h);
    const tiles=f.tiles.map(t=>{
      const s=factor*t.s,x=factor*(swap?t.y:t.x),y=factor*(swap?t.x:t.y);
      return {x:lr?w-x-s:x,y:ud?h-y-s:y,s,m:factor**3*t.m};
    });
    return {w,h,tiles,k:f.k,sum:f.sum*factor**3,factor};
  }
  function sheet(f,i){
    const {w,h,tiles,sum,factor}=f,t=tiles.find(g=>g.s===factor*size);
    const width=zoom?Math.min(w,2.3*t.s):w,height=zoom?Math.min(h,2.3*t.s):h;
    const span=Math.max(width,height),margin=span/80;
    const bound=(a,d,s)=>Math.max(0,Math.min(d-s,a+(t.s-s)/2));
    const l=bound(t.x,w,width),u=bound(t.y,h,height);
    const view=[l-margin,u-margin,width+2*margin,height+2*margin].join(" ");
    const show=tiles.filter(p=>p.x<l+width&&p.y<u+height&&p.x+p.s>l&&p.y+p.s>u);
    const groups=show.sort((a,b)=>(a.s===t.s)-(b.s===t.s)).map(({x,y,s})=>{
      const selected=s===t.s,changed=compare&&moved.has(s);
      const font=Math.min(span/21,s/(String(s).length*.7+.65));
      return '<g data-sqtile="'+(s/factor)+'" tabindex="0" role="button" aria-pressed="'+selected+
        '" aria-label="边长 '+s+(changed?'，位置不同':'')+'" class="'+(changed?'sqMoved':'')+'">'+
        '<rect x="'+x+'" y="'+y+'" width="'+s+'" height="'+s+'"/>'+
        (font>=span/36?'<text x="'+(x+s/2)+'" y="'+(y+s/2)+'" font-size="'+font+'">'+s+'</text>':'')+'</g>';
    }).join("");
    const ring=t.s<span/19?'<circle cx="'+(t.x+t.s/2)+'" cy="'+(t.y+t.s/2)+'" r="'+(span/24)+'"/>':'';
    const head=rectangular?(i?'变换后':'变换前')+'　外框 '+w+' × '+h:'序号 '+(f.k+1)+'　外框边长 '+w;
    const title=tiles.length+' 阶简单完美'+(rectangular?'矩形':'正方形');
    const ratio=rectangular?'<i>M</i> / (<i>W</i>+<i>H</i>)³ = '+sum+' / '+(w+h)+'³':
      '<i>M</i> / <i>W</i>³ = '+sum+' / '+w+'³';
    return '<div data-sqpage="'+i+'"><div>'+head+'</div>'+
      '<svg viewBox="'+view+'" aria-label="'+title+'">'+groups+ring+'</svg>'+
      '<div class="sqRead">'+(rectangular?'<span>边长 '+t.s+'</span>':'')+
      '<span>左上角 ('+t.x+', '+t.y+')</span><span>权 '+t.m+'</span></div>'+
      '<div class="sqRatio">'+ratio+'</div></div>';
  }
  $("sqSteps").innerHTML=["第一个","上一个","下一个","最后一个"].map((t,i)=>pairButton("sqgo",i,t)).join("");
  function draw(){
    const forms=compare?pair:[layout(row,k)];
    if(rectangular)forms.push(transform(forms[0]));
    const sizes=forms[0].tiles.map(t=>t.s).sort((a,b)=>a-b);
    if(!sizes.includes(size))size=sizes[sizes.length-1];
    if(rectangular)$("sqTabs").innerHTML=["交换横纵坐标","左右反射","上下反射","边长加倍"]
      .map((t,i)=>pairButton("sqmotion",i,t,motion[i])).join("")+pairButton("sqmotion",4,"恢复原图");
    else $("sqTabs").innerHTML=pairButton("sqtab",0,"所列剖分",!compare)+pairButton("sqtab",1,"比较两个 25 阶剖分",compare);
    $("sqNav").hidden=compare;
    order.value=String(row.n);
    index.value=String(k+1);
    index.max=String(number(row));
    $("sqCount").textContent='已列 '+number(row)+' 个';
    $("sqSteps").querySelectorAll("button").forEach((b,i)=>{b.disabled=i<2?k===0:k===number(row)-1;});
    $("sqHead").innerHTML=(rectangular?(motion[3]?'所有长度同时加倍后，权之和增至原来的 8 倍。':'两幅图中的比值相同。'):'边长 <b>'+size+'</b>')+(compare?
      '　<span class="'+(moved.has(size)?'sqChange':'')+'">'+(moved.has(size)?'位置不同':'位置相同')+'</span>':'');
    $("sqPlots").classList.toggle("sqPair",compare||rectangular);
    $("sqPlots").innerHTML=forms.map(sheet).join("");
    $("sqPick").innerHTML=sizes.map(s=>'<button data-sqsize="'+s+'" aria-label="边长 '+s+
      '" aria-pressed="'+(s===size)+'" class="'+(compare&&moved.has(s)?'sqChange':'')+'">'+s+'</button>').join("");
    $("sqZoom").textContent=zoom?"还原":"放大所选小正方形";
    $("sqZoom").setAttribute("aria-pressed",String(zoom));
    $("sqNote").textContent=(compare?'两图中着色的 8 个小正方形的位置不同。相似时两个比值必相等。':'序号按比值从小到大排列。')+
      (zoom?'图中只显示所选小正方形及其附近部分。':rectangular?'点选一个小正方形或下方的边长，比较它在两图中的位置。':'点选图中的小正方形或下方的边长，查看其位置和权。')+
      '从外框的左上角起，横坐标向右，纵坐标向下。';
  }
  function move(i){
    k=Math.max(0,Math.min(number(row)-1,i));
    zoom=false;size=0;draw();
  }
  order.onchange=()=>{row=rows.find(r=>r.n===+order.value);move(0);};
  index.onchange=()=>{
    if(index.value!==String(k+1))move(Number.isInteger(index.valueAsNumber)?index.valueAsNumber-1:k);
  };
  index.onkeydown=e=>{if(e.key==="Enter"){e.preventDefault();index.onchange();}};
  panel.addEventListener("keydown",e=>{
    if(e.target.matches("[data-sqtile]")&&(e.key===" "||e.key==="Enter")){
      e.preventDefault();e.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  });
  panel.addEventListener("click",e=>{
    const el=e.target.closest("button,[data-sqtile]");
    if(!el)return;
    if(el.id==="sqZoom"){zoom=!zoom;draw();return;}
    const key=Object.keys(el.dataset)[0],i=Number(el.dataset[key]);
    const side=el.closest("[data-sqpage]");
    if(key==="sqgo")move([0,k-1,k+1,number(row)-1][i]);
    else{
      if(key==="sqtab"){compare=!!i;zoom=false;size=compare?135:0;}
      else if(key==="sqmotion"){
        if(i===4)motion=[false,false,false,false];
        else motion[i]=!motion[i];
      }else size=i;
      draw();
    }
    const part=side?'[data-sqpage="'+side.dataset.sqpage+'"] ':'';
    const next=panel.querySelector(part+'[data-'+key+'="'+i+'"]');
    (next?.disabled?index:next)?.focus({preventScroll:true});
  });
  draw();
}

const allTenViews=new Map([
  ["text-4.7-levelfourteen",0],["text-4.7-levelallten",0],
  ["text-4.7-levelwhich",2],["text-4.7-levelliteral",2],["text-4.7-levelsquarepart",2]
]);
function allTenPanel(){
  return '<figure class="viz" id="allTenPanel"><div class="vizBar" id="atFilter"></div>'+
    '<div id="atForm" class="vizBar"></div><div id="atNav" class="vizBar"></div>'+
    '<div id="atPages"></div><div class="vizBar" id="atSizes"></div>'+
    '<div id="atResult" aria-live="polite"></div><figcaption id="atHint"></figcaption></figure>';
}
function initAllTen(id){
  const panel=$("allTenPanel"),forms=db.tenCases.forms;
  const compound=f=>f.tiles.some(([x,y,s])=>x+s===f.w&&s===f.h&&y===0);
  const groups=[forms.map((_,i)=>i),[],[]];
  forms.forEach((f,i)=>groups[compound(f)?2:1].push(i));
  const partner=i=>forms.findIndex((g,j)=>i!==j&&g.w===forms[i].w&&g.h===forms[i].h);
  const sizes=i=>forms[i].tiles.map(t=>t[2]).sort((a,b)=>a-b);
  let mode=allTenViews.get(id),n=groups[mode][0],compare=id==="text-4.7-levelliteral",s=sizes(n)[0];
  function page(i){
    const f=forms[i],w=f.w,h=f.h,part=compound(f);
    const m=f.tiles.reduce((u,[x,y,d])=>u+d*((2*x+d-w)**2+(2*y+d-h)**2),0);
    const [l,t]=f.tiles.find(a=>a[2]===s);
    const tags=f.tiles.map(([x,y,d])=>{
      const v=Math.min(w/24,d*.55);
      return '<g data-attile="'+d+'" tabindex="0" role="button" aria-label="边长 '+d+'" aria-pressed="'+(d===s)+'">'+
        '<rect x="'+x+'" y="'+y+'" width="'+d+'" height="'+d+'"/>'+
        (d*26>=w?'<text x="'+(x+d/2)+'" y="'+(y+d/2)+'" font-size="'+v+'">'+d+'</text>':'')+'</g>';
    }).join("");
    const mark=s*20<w?'<circle class="atMark" cx="'+(l+s/2)+'" cy="'+(t+s/2)+'" r="'+(w/32)+'"/>':'';
    const box=part?'<rect class="atOutline" x="0" y="0" width="'+(w-h)+'" height="'+h+'"/>':'';
    return '<div data-atpage="'+i+'"><b>序号 '+(i+1)+'　'+(part?'复合':'简单')+'</b>　外框 '+w+' × '+h+
      '<svg viewBox="-1 -1 '+(w+2)+' '+(h+2)+'" aria-label="10 阶完美矩形 '+(i+1)+'">'+tags+box+mark+
      '</svg><div>边长 '+s+'　左上角 ('+l+', '+t+')</div>'+
      '<div>'+(part?'较小的矩形 '+(w-h)+' × '+h:'不含较小的方化矩形')+'</div>'+
      '<div>M/(W+H)³ = '+m+'/'+(w+h)**3+'</div></div>';
  }
  function draw(){
    const list=groups[mode],other=partner(n),show=compare&&other!==-1;
    $("atFilter").innerHTML=["全部","简单","复合"].map((l,i)=>
      pairButton("atfilter",i,l+" "+groups[i].length+" 个",mode===i)).join("");
    $("atForm").innerHTML=list.map(i=>pairButton("atnumber",i,i+1,n===i)).join("");
    $("atNav").innerHTML=pairButton("atstep",-1,"上一个")+pairButton("atstep",1,"下一个")+
      (other<0?'':pairButton("atpair",1,show?"只看一个":"比较同一外框的两个剖分",show));
    $("atPages").classList.toggle("atDouble",show);
    $("atPages").innerHTML=page(n)+(show?page(other):"");
    $("atSizes").innerHTML='边长　'+sizes(n).map(v=>pairButton("atside",v,v,s===v)).join("");
    $("atResult").textContent=show?'这两个剖分的外框和各小正方形的边长相同，但相似不变量不同。':
      (other<0?'':(s===forms[n].h?'单独接上的正方形。':'虚线框内的 9 个小正方形恰好拼成一个矩形。'));
    $("atHint").textContent="点选小正方形或下方的边长，查看它的位置。坐标原点为外框的左上角。";
  }
  panel.addEventListener("keydown",e=>{
    const g=e.target.closest("[data-attile]");
    if(g&&(e.key==="Enter"||e.key===" ")){e.preventDefault();g.dispatchEvent(new MouseEvent("click",{bubbles:true}));}
  });
  panel.addEventListener("click",e=>{
    const g=e.target.closest("button,[data-attile]");
    if(!g)return;
    const key=Object.keys(g.dataset)[0],v=Number(g.dataset[key]),list=groups[mode],p=g.closest("[data-atpage]");
    if(key==="atfilter"){mode=v;n=groups[v][0];compare=false;}
    else if(key==="atnumber")n=v;
    else if(key==="atstep")n=list[(list.indexOf(n)+v+list.length)%list.length];
    else if(key==="atpair")compare=!compare;
    else s=v;
    if(!sizes(n).includes(s))s=sizes(n)[0];
    if(partner(n)<0)compare=false;
    draw();
    const src=p?'[data-atpage="'+p.dataset.atpage+'"] ':'';
    panel.querySelector(src+'[data-'+key+'="'+v+'"]')?.focus({preventScroll:true});
  });
  draw();
}

const insideViews=new Set(["text-4.7-levelcopies","text-4.7-levelinside"]);
function insidePanel(){
  return '<figure class="viz" id="insidePanel"><div class="vizBar" id="inKind"></div>'+
    '<div class="vizBar" id="inStep"></div><div id="inPlots"></div>'+
    '<div class="vizBar" id="inSizes"></div><div id="inResults" aria-live="polite"></div>'+
    '<figcaption id="inHelp"></figcaption></figure>';
}
function initInside(id){
  const panel=$("insidePanel"),forms=db.bands.find(q=>q.n===13).forms,base=db.flows.tiling.figures[0];
  const names=["第一种","第二种","第三种","第四种"];
  let mode=id.endsWith("inside")?1:0,k=0,selected=mode?18:24;
  const at=(tiles,s)=>tiles.find(v=>v[2]===s);
  function picture(label,w,h,tiles,scale,mark){
    const u=332/Math.max(w,h);
    const cells=tiles.map(([x,y,s])=>{
      const active=!mark||x+s<=132&&y+s<=128;
      const box='<rect x="'+x*u+'" y="'+y*u+'" width="'+s*u+'" height="'+s*u+'"/>'+
        (s*u>=16?'<text x="'+(x+s/2)*u+'" y="'+(y+s/2)*u+'" font-size="'+Math.min(16,s*u*.52)+'">'+s+'</text>':'');
      return active?'<g data-inside="'+s/scale+'" role="button" tabindex="0" aria-label="边长 '+s+
        '" aria-pressed="'+(s===selected*scale)+'">'+box+'</g>':'<g class="inPlain">'+box+'</g>';
    });
    const rect=mark?'<rect class="inBox" x="0" y="0" width="'+132*u+'" height="'+128*u+'"/>':'';
    const [x,y,s]=at(tiles,selected*scale);
    return '<div><strong>'+label+'</strong>　'+w+' × '+h+
      '<svg viewBox="-5 -5 '+(u*w+10)+' '+(u*h+10)+'" aria-label="'+label+'">'+cells.join("")+rect+'</svg>'+
      '<div>边长 '+s+'　左上角 ('+x+', '+y+')</div></div>';
  }
  function draw(){
    const a=mode?base.pieces:forms[4].tiles,b=mode?forms[213+k]:forms[5];
    const left=at(a,selected),right=at(b.tiles,selected*(mode?4:1));
    $("inKind").innerHTML=pairButton("inkind",0,"两个简单完美矩形",mode===0)+
      pairButton("inkind",1,"四个复合完美矩形",mode===1);
    $("inStep").hidden=!mode;
    $("inStep").innerHTML=mode?names.map((name,i)=>pairButton("inpose",i,name,i===k)).join(""):"";
    $("inPlots").innerHTML=(mode?picture("图 4.29",base.w,base.h,a,1,false):
      picture(names[0],forms[4].w,forms[4].h,a,1,false))+
      picture(mode?"复合剖分":names[1],b.w,b.h,b.tiles,mode?4:1,mode===1);
    $("inSizes").innerHTML=(mode?"原图中的边长":"边长")+a.map(v=>v[2]).sort((x,y)=>x-y)
      .map(s=>pairButton("insize",s,s,selected===s)).join("");
    const moves=[k%2===0&&"左右反射",k<2&&"上下反射"].filter(Boolean);
    $("inResults").textContent=mode?"放大 4 倍　"+(moves.join("、")||"不作反射"):
      (left[0]===right[0]&&left[1]===right[1]?"位置相同":"位置不同");
    $("inHelp").innerHTML=(mode?"虚线框内的 9 个小正方形拼成一个 132×128 的矩形。其余 4 个小正方形保持不动。":
      "这两幅图各有 13 个小正方形，边长一一相同。")+"点选一个小正方形或边长，可以在两图中找到对应位置。"+
      ' <a href="#text-4.7-level213">查看横纵坐标表</a>';
  }
  panel.addEventListener("keydown",ev=>{
    if(ev.target.matches("g[data-inside]")&&(ev.key==="Enter"||ev.key===" ")){
      ev.preventDefault();ev.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  });
  panel.addEventListener("click",ev=>{
    const el=ev.target.closest("[data-inside],button");
    if(!el)return;
    const d=el.dataset,key=Object.keys(d)[0],focus=el===document.activeElement;
    const pos=Array.from(panel.querySelectorAll('[data-'+key+'="'+d[key]+'"]')).indexOf(el);
    if(d.inkind!==undefined){
      const next=Number(d.inkind);
      if(mode!==next){mode=next;selected=mode?18:24;}
    }else if(d.inpose!==undefined)k=Number(d.inpose);
    else selected=Number(d.insize||d.inside);
    draw();
    if(focus)panel.querySelectorAll('[data-'+key+'="'+d[key]+'"]')[pos]?.focus({preventScroll:true});
  });
  draw();
}

const latticeViews=new Set(["text-4.7-levelcorners","text-4.7-levelinvariant","text-4.7-levelnarrow"]);
function latticePanel(){
  return '<figure class="viz" id="latticePanel"><div id="ltModels" class="vizBar"></div>'+
    '<div id="ltModes" class="vizBar"></div><div id="ltRows"><div id="ltPlot"></div>'+
    '<div><div id="ltTotals"></div><div id="ltNumbers"></div>'+
    '<div id="ltArrow" class="vizBar"></div><div id="ltPick" aria-live="polite"></div></div></div>'+
    '<figcaption id="ltHelp"></figcaption></figure>';
}
function initLattice(id){
  const panel=$("latticePanel");
  const forms=db.bands.find(q=>q.n===13).forms;
  const figures=db.flows.tiling.figures;
  const labels=["图 4.29","图 4.30","13 阶第一种","13 阶第二种"];
  const names=["两次都未选中","只按纵坐标选中","只按横坐标选中","两次都选中"];
  const modes=["按纵坐标选取","按横坐标选取","两种选法"];
  const tips=["按上边的纵坐标分组，每组取最靠左的小正方形。","按左边的横坐标分组，每组取最靠上的小正方形。"];
  const which=id.endsWith("invariant")?3:id.endsWith("narrow")?1:0;
  let model=which,mode=2,size=[18,50,11,11][model];
  function draw(){
    const f=model<2?figures[model]:forms[model+2],tiles=f.pieces||f.tiles;
    const sides=tiles.map(t=>t[2]).sort((a,b)=>a-b);
    const [x,y]=tiles.find(t=>t[2]===size);
    const first=([u,v])=>Number(!tiles.some(([a,b])=>b===v&&a<u))+
      2*Number(!tiles.some(([a,b])=>a===u&&b<v));
    const xs=[...new Set(tiles.map(t=>t[0]).concat(f.w))].sort((a,b)=>a-b);
    const ys=[...new Set(tiles.map(t=>t[1]).concat(f.h))].sort((a,b)=>a-b);
    const m=tiles.length,a=xs.length,b=ys.length,ratio=340/Math.max(f.w,f.h);
    const w=f.w*ratio,h=f.h*ratio,X=x*ratio,Y=y*ratio;
    $("ltModels").innerHTML=labels.map((t,j)=>pairButton("ltmodel",j,t,j===model)).join("");
    $("ltModes").innerHTML=modes.map((t,j)=>pairButton("ltmode",j,t,j===mode)).join("");
    const numbers=[];
    const cells=tiles.map(([u,v,s])=>{
      const k=first([u,v])&(mode+1),l=s*ratio,p=u*ratio,q=v*ratio;
      if(l>=17){
        const color=s===size?"accent":["surface","tint","gold","side"][k];
        numbers.push('<text x="'+(p+l/2)+'" y="'+(q+l/2)+'" font-size="'+Math.min(17,l*.52)+
          '" style="stroke:var(--'+color+');fill:var(--'+(s===size?"surface":"ink")+')">'+s+'</text>');
      }
      return '<g role="button" tabindex="0" data-ltcell="'+s+'" class="ltClass'+k+
        '" aria-pressed="'+(s===size)+'" aria-label="边长 '+s+'，'+names[first([u,v])]+'">'+
        '<rect x="'+p+'" y="'+q+'" width="'+l+'" height="'+l+'"/></g>';
    }).join("");
    const guides=(mode===0?"":'<path d="M'+X+' -5V'+(h+5)+'"/>')+
      (mode===1?"":'<path d="M-5 '+Y+'H'+(w+5)+'"/>');
    const corners=tiles.map(([u,v])=>{
      const k=first([u,v])&(mode+1);
      return k?'<circle data-ltmark="'+k+'" cx="'+u*ratio+'" cy="'+v*ratio+'" r="'+(k===3?5:3.8)+'"/>':"";
    }).join("");
    $("ltPlot").innerHTML='<svg viewBox="-8 -8 '+(w+16)+' '+(h+16)+'" aria-label="'+labels[model]+
      '">'+cells+guides+numbers.join('')+corners+'</svg><div>'+f.w+' × '+f.h+'　m = '+m+'</div>';
    $("ltTotals").innerHTML='横坐标数 a = '+a+'　纵坐标数 b = '+b+
      '<strong>a + b = '+(a+b)+(a+b===m+3?' = ':' &lt; ')+(m+3)+' = m + 3</strong>';
    const line=(s,arr,t)=>'<div><span>'+s+'</span>'+arr.map(i=>i===t?'<b>'+i+'</b>':i).join("　")+'</div>';
    $("ltNumbers").innerHTML=line("横坐标",xs,x)+line("纵坐标",ys,y);
    const i=sides.indexOf(size);
    $("ltArrow").innerHTML=pairButton("ltstep",-1,"上一个",false)+'<b>边长 '+size+'</b>'+pairButton("ltstep",1,"下一个",false);
    const k=first([x,y]);
    $("ltPick").innerHTML='左上角 ('+x+', '+y+')<br><strong>'+names[k]+'</strong>';
    $("ltHelp").textContent=(mode<2?tips[mode]:tips.join(""))+
      "点选小正方形，查看它与同组小正方形的相对位置。虚线经过所选小正方形的左上角。外框的右边和下边也计入坐标数。";
    return [sides,i];
  }
  let state=draw();
  panel.addEventListener("keydown",ev=>{
    if(ev.target.matches("g[data-ltcell]")&&(ev.key==="Enter"||ev.key===" ")){
      ev.preventDefault();ev.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  });
  panel.addEventListener("click",ev=>{
    const el=ev.target.closest("[data-ltcell],button");
    if(!el)return;
    const d=el.dataset,key=Object.keys(d)[0],focus=el===document.activeElement;
    if(d.ltmodel!==undefined){
      model=Number(d.ltmodel);
      if(model<2||!forms[model+2].tiles.some(t=>t[2]===size))size=[18,50,11,11][model];
    }else if(d.ltmode!==undefined)mode=Number(d.ltmode);
    else if(d.ltstep!==undefined){
      const [sides,i]=state;
      size=sides[(i+Number(d.ltstep)+sides.length)%sides.length];
    }else size=Number(d.ltcell);
    state=draw();
    if(focus)panel.querySelector('[data-'+key+'="'+d[key]+'"]')?.focus({preventScroll:true});
  });
}

const axmatchViews=new Set(["text-4.7-axisaddress","text-4.7-axisboxes","text-4.7-axisfourteen",
  "text-4.7-axisfifteen","text-4.7-axissixteen","text-4.7-axisseven","text-4.7-axislookup"]);
function axmatchPanel(){
  return '<figure class="viz" id="axmatchPanel"><div class="vizBar" id="axOrder"></div>'+
    '<div class="vizBar" id="axNav"></div><div id="axCount"></div>'+
    '<div id="axPair"><div><div id="axPlot"></div><div id="axBox"></div></div>'+
    '<div><div id="axOptions" class="vizBar"></div><div id="axCurrent" aria-live="polite"></div>'+
    '<div id="axGrid"></div><div id="axExplain"></div></div></div>'+
    '<div id="axSizes" class="vizBar"></div><figcaption>点选小正方形，逐项核对横坐标和纵坐标。</figcaption></figure>';
}
function initAxmatch(id){
  const panel=$("axmatchPanel"),{layout,number}=tileLayouts;
  const models=db.axisCases;
  let row=models[id.endsWith("sixteen")?2:id.endsWith("fifteen")?1:0],filter=0,k=row.simple,side=0,zoom=false;
  function findBox(f){
    const {tiles,w,h}=f;
    for(const a of tiles)for(const b of tiles){
      const x=a.x,y=a.y,r=b.x+b.s,d=b.y+b.s;
      if(a===b||b.x<x||b.y<y||x+a.s>r||y+a.s>d||(x===0&&y===0&&r===w&&d===h))continue;
      const inside=tiles.filter(t=>t.x>=x&&t.y>=y&&t.x+t.s<=r&&t.y+t.s<=d);
      if(inside.reduce((sum,t)=>sum+t.s*t.s,0)===(d-y)*(r-x))return {x,y,r,d,inside};
    }
    return null;
  }
  function plot(f,t,box){
    const {tiles,w,h}=f;
    const width=zoom?Math.min(w,t.s*2.6):w,height=zoom?Math.min(h,t.s*2.6):h;
    const l=Math.max(0,Math.min(w-width,t.x+(t.s-width)/2));
    const u=Math.max(0,Math.min(h-height,t.y+(t.s-height)/2));
    const ratio=320/Math.max(width,height);
    const view=[l*ratio-5,u*ratio-5,width*ratio+10,height*ratio+10].join(" ");
    const frame=(x,y,a,b,cls="")=>'<rect class="'+cls+'" x="'+x*ratio+'" y="'+y*ratio+
      '" width="'+a*ratio+'" height="'+b*ratio+'"/>';
    const items=tiles.filter(p=>p.x<l+width&&p.x+p.s>l&&p.y<u+height&&p.y+p.s>u)
      .sort((p,q)=>(p===t)-(q===t)).map(p=>{
        const {x,y,s}=p,d=s*ratio;
        const text=d>=(s>=100?30:20)?'<text x="'+(x+s/2)*ratio+'" y="'+(y+s/2)*ratio+
          '" font-size="'+Math.min(16,d*1.46/(String(s).length+1))+'">'+s+'</text>':"";
        return '<g role="button" tabindex="0" data-axcell="'+s+'" aria-label="边长 '+s+
          '" aria-pressed="'+(p===t)+'">'+frame(x,y,s,s,box?.inside.includes(p)?"axInner":"")+text+'</g>';
      }).join("");
    const outline=box?frame(box.x,box.y,box.r-box.x,box.d-box.y,"axBorder"):"";
    $("axPlot").innerHTML='<svg aria-label="候选剖分 '+(k+1)+'" viewBox="'+view+'">'+items+outline+
      '</svg><div>外框 '+w+' × '+h+'　'+(box?"复合":"简单")+'</div>';
    $("axBox").innerHTML=box?'虚线框内的 '+box.inside.length+' 个小正方形拼成较小的矩形。<br>'+
      (box.r-box.x)+' × '+(box.d-box.y)+'　左上角 ('+box.x+', '+box.y+')':"";
  }
  function limits(){
    return [filter===2?row.simple:0,filter===1?row.simple:number(row.forms)];
  }
  function draw(){
    const {forms,simple,groups}=row,n=forms.n,total=number(forms),[lo,hi]=limits();
    const [first,r,c]=groups.find(([start,rows,cols])=>start<=k&&k<start+rows*cols)||[k,1,1];
    const family=Array.from({length:r*c},(_,i)=>layout(forms,first+i));
    const f=family[k-first],box=findBox(f);
    const sizes=f.tiles.map(t=>t.s).sort((a,b)=>a-b);
    const locate=(g,s)=>g.tiles.find(t=>t.s===s);
    if(!sizes.includes(side)){
      const varied=sizes.map(s=>new Set(family.map(g=>{const t=locate(g,s);return [t.x,t.y].join(",");})).size);
      side=sizes[varied.lastIndexOf(Math.max(...varied))];
    }
    const t=locate(f,side);
    $("axOrder").innerHTML=models.map((d,i)=>pairButton("axn",i,d.forms.n+" 阶",row===d)).join("")+
      '<span aria-hidden="true">·</span>'+["全部","简单","复合"].map((s,i)=>pairButton("axkind",i,s,i===filter)).join("");
    $("axNav").innerHTML=pairButton("axstep",-1,"上一个",false)+
      '<label>序号 <input id="axIndex" type="number" min="'+(lo+1)+'" max="'+hi+'" value="'+(k+1)+
      '" inputmode="numeric"></label>'+pairButton("axstep",1,"下一个",false);
    $("axCount").textContent=(row.bad.length?"已排除 "+row.bad.length+" 种小正方形重叠的配对。":"")+"共 "+total+" 个，排除 "+(total-simple)+" 个复合剖分，余下 "+simple+" 个。";
    plot(f,t,box);
    $("axOptions").innerHTML=pairButton("axzoom",0,zoom?"还原":"放大",zoom)+
      (!box?pairButton("axkind",2,"查看复合剖分",false):"");
    $("axCurrent").innerHTML='<b>边长 '+t.s+'</b>　左上角 ('+t.x+', '+t.y+')';
    const entries=family.map(g=>locate(g,side));
    const tables=[];
    for(let a=0;a<c;a+=4){
      const end=Math.min(a+4,c);
      const head=entries.slice(a,end).map(p=>'<th scope="col">左边<br>'+p.x+'</th>').join("");
      const body=Array.from({length:r},(_,i)=>'<tr><th scope="row">上边 '+entries[c*i].y+'</th>'+
        entries.slice(c*i+a,c*i+end).map((p,j)=>{
          const z=first+c*i+a+j;
          return '<td>'+pairButton("axpick",z,String(z+1),z===k)+'</td>';
        }).join("")+'</tr>').join("");
      tables.push('<table><caption>同组配对'+(c>4?' · '+(a+1)+'–'+end+' 列':'')+
        '</caption><thead><tr><th>序号</th>'+head+'</tr></thead><tbody>'+body+'</tbody></table>');
    }
    $("axGrid").innerHTML=tables.join("");
    $("axExplain").classList.toggle("axSingle",r*c===1);
    $("axExplain").textContent=r*c>1?"点选一个格子，查看该行的纵坐标表与该列的横坐标表给出的剖分。":
      "纵坐标表 1　横坐标表 1";
    $("axSizes").innerHTML=sizes.map(s=>pairButton("axsize",s,s,s===side)).join("");
  }
  function jump(){
    const [lo,hi]=limits(),value=$("axIndex").valueAsNumber;
    k=Number.isInteger(value)?Math.max(lo,Math.min(hi-1,value-1)):k;
    side=0;zoom=false;draw();
  }
  panel.addEventListener("change",ev=>{if(ev.target.id==="axIndex")jump();});
  panel.addEventListener("keydown",ev=>{
    if(ev.key==="Enter"&&ev.target.id==="axIndex"){
      ev.preventDefault();jump();$("axIndex").focus({preventScroll:true});
    }else if(ev.target.matches("g[data-axcell]")&&(ev.key==="Enter"||ev.key===" ")){
      ev.preventDefault();ev.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  });
  panel.addEventListener("click",ev=>{
    const el=ev.target.closest("button,[data-axcell]");
    if(!el)return;
    const key=Object.keys(el.dataset)[0],i=Number(el.dataset[key]),focus=el===document.activeElement;
    if(key==="axn"){row=models[i];k=filter===1?0:row.simple;}
    if(key==="axkind"){filter=i;k=limits()[0];}
    if(key==="axstep"){
      const [lo,hi]=limits();
      k=lo+(k-lo+i+hi-lo)%(hi-lo);
    }
    if(key==="axpick")k=i;
    if(key==="axzoom")zoom=!zoom;
    if(key==="axcell"||key==="axsize")side=i;
    if(["axn","axkind","axstep"].includes(key)){side=0;zoom=false;}
    draw();
    if(focus)panel.querySelector('[data-'+key+'="'+i+'"]')?.focus({preventScroll:true});
  });
  draw();
}

const axcrossViews=new Set(["text-4.7-axisoverlap","text-4.7-axisdisjoint","text-4.7-axistwins"]);
function axcrossPanel(){
  return '<figure class="viz" id="axcrossPanel"><div class="vizBar" id="aoTabs"></div>'+
    '<div class="vizBar" id="aoTools"></div><div id="aoBoards"></div>'+
    '<div id="aoReadout" aria-live="polite"></div><div class="vizBar" id="aoSizes"></div>'+
    '<figcaption id="aoNote"></figcaption></figure>';
}
function initAxcross(id){
  const panel=$("axcrossPanel"),data=db.axisCases.find(m=>m.forms.n===16);
  const pair=data.groups.find(([f,r,c])=>f<data.simple&&r===2&&c===1)[0];
  const twins=[0,1].map(i=>tileLayouts.layout(data.forms,pair+i));
  const bad=data.bad.map(b=>({w:b.width,h:b.height,tiles:b.tiles.map(([x,y,s])=>({x,y,s}))}));
  const locate=(f,s)=>f.tiles.find(t=>t.s===s);
  const coord=t=>"("+t.x+", "+t.y+")";
  const bot=t=>t.y+t.s,rt=t=>t.x+t.s;
  const used=(f,key)=>new Set(f.tiles.flatMap(t=>[t[key],t[key]+t.s])).size;
  let mode=id.endsWith("twins")?3:0,zoom=false,only=false;
  let a,b;
  function reset(){
    zoom=false;only=false;
    [a,b]=[[33,1],[53,17],[33,8],[196,0]][mode];
  }
  function picture(f,p,q,hit,kind){
    const {w,h,tiles}=f;
    const v=hit||p;
    const size=Math.max(6,Math.max(v.s||0,v.dx||0,v.dy||0)*2.45);
    const width=zoom?Math.min(w,size):w,height=zoom?Math.min(h,size):h;
    const l=Math.min(w-width,Math.max(0,v.x+((v.dx||v.s)-width)/2));
    const u=Math.min(h-height,Math.max(0,v.y+((v.dy||v.s)-height)/2));
    const scale=342/Math.max(width,height);
    const dim=(x,y,s,t,cls)=>'<rect x="'+(x-l)*scale+'" y="'+(y-u)*scale+'" width="'+s*scale+
      '" height="'+t*scale+'" class="'+cls+'"/>';
    const parts=tiles.filter(t=>(!only||!q||t===p||t===q)&&t.x<l+width&&rt(t)>l&&t.y<u+height&&bot(t)>u)
      .sort((x,y)=>Number(x===p||x===q)-Number(y===p||y===q)||y.s-x.s)
      .map(t=>{
        const chosen=t===p||t===q,side=t.s*scale;
        const desc=chosen?(t===p?"aoBlue":"aoOrange"):"aoBase";
        const label=(!q||!chosen||!hit)&&side>=(t.s>=100?36:23)?'<text x="'+(t.x+t.s/2-l)*scale+
          '" y="'+(t.y+t.s/2-u)*scale+'" font-size="'+Math.min(16,side*1.5/(String(t.s).length+1))+'">'+t.s+'</text>':"";
        return '<g role="button" tabindex="0" aria-label="边长 '+t.s+'" aria-pressed="'+chosen+
          '" data-aocell="'+t.s+'">'+dim(t.x,t.y,t.s,t.s,desc)+label+'</g>';
      }).join("");
    let band="";
    if(hit){
      band=dim(hit.x,hit.y,hit.dx,hit.dy,"aoHit");
      if(Math.min(hit.dx,hit.dy)*scale<16)band+='<circle class="aoHalo" cx="'+
        (hit.x+hit.dx/2-l)*scale+'" cy="'+(hit.y+hit.dy/2-u)*scale+'" r="10"/>';
    }
    return '<svg aria-label="'+kind+'" viewBox="-2 -2 '+(width*scale+4)+' '+(height*scale+4)+'">'+
      (hit?'<defs><pattern id="aoHatch" patternUnits="userSpaceOnUse" width="7" height="7">'+
        '<rect width="7" height="7" fill="#f7cc80"/><path d="M-1 1L1 -1 M0 7L7 0 M6 8L8 6" stroke="#2d5269" stroke-width="2.5"/>'+
        '</pattern></defs>':"")+dim(0,0,w,h,"aoBase")+parts+band+'</svg>';
  }
  function overlap(f){
    const p=locate(f,a),q=locate(f,b),x=Math.max(p.x,q.x),y=Math.max(p.y,q.y);
    const dx=Math.min(rt(p),rt(q))-x,dy=Math.min(bot(p),bot(q))-y;
    const hit=dx>0&&dy>0?{x,y,dx,dy}:null;
    const label=(t,i)=>'<div class="aoTag aoTag'+i+'"><b>边长 '+t.s+'</b>　左上角 '+coord(t)+
      '<br>右边 '+rt(t)+'　下边 '+bot(t)+'</div>';
    $("aoBoards").innerHTML='<div>'+picture(f,p,q,hit,"外框 "+f.w+" × "+f.h)+
      '<div>外框 '+f.w+' × '+f.h+'</div></div><div class="aoDetails">'+label(p,1)+label(q,2)+
      (hit?'<div>公共部分的面积　'+dx+' × '+dy+' = '+dx*dy+'<br>单位方格的左上角　'+coord(hit)+'</div>':"")+'</div>';
    $("aoReadout").textContent=hit?"有公共内点，不能得到剖分。":"这两个小正方形没有公共内点。";
    $("aoNote").textContent="点选两个边长，查看相应的两个小正方形。"+(hit?"蓝色与橙色的公共部分用斜线标出。":"");
  }
  function together(){
    const points=twins.map(f=>locate(f,a));
    $("aoBoards").innerHTML=twins.map((f,i)=>{
      const t=points[i],nx=used(f,"x"),ny=used(f,"y"),title=i?"第二种剖分":"第一种剖分";
      return '<div><b>'+title+'　'+f.w+' × '+f.h+'</b>'+picture(f,t,null,null,title)+
        '<div>边长 '+a+'　左上角 '+coord(t)+'</div><div>横坐标数 '+nx+'　纵坐标数 '+ny+
        '<br>坐标数之和 '+(nx+ny)+'</div></div>';
    }).join("");
    $("aoReadout").textContent=points[0].y===points[1].y?"所选两个小正方形的位置相同。":"横坐标相同，纵坐标不同。";
    $("aoNote").textContent="点选一个边长，比较两个剖分中相应小正方形的位置。计入外框的右边和下边。";
  }
  function draw(){
    const two=mode===3;
    $("aoTabs").innerHTML=["第一组","第二组","第三组","相同的横坐标表"].map((s,i)=>pairButton("aomode",i,s,i===mode)).join("");
    $("aoTools").innerHTML=pairButton("aozoom",0,zoom?"整个外框":"局部放大",zoom)+
      (two?"":pairButton("aoonly",0,only?"全部小正方形":"只看所选的两个",only))+pairButton("aoreset",0,"恢复本组");
    const f=two?twins[0]:bad[mode];
    if(two)together();else overlap(f);
    $("aoSizes").innerHTML=f.tiles.map(t=>t.s).sort((x,y)=>x-y).map(s=>pairButton("aosize",s,s,s===a||s===b)).join("");
  }
  panel.addEventListener("keydown",ev=>{
    if(ev.target.matches("g[data-aocell]")&&(ev.key==="Enter"||ev.key===" ")){
      ev.preventDefault();ev.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  });
  panel.addEventListener("click",ev=>{
    const el=ev.target.closest("button,[data-aocell]");
    if(!el)return;
    const key=Object.keys(el.dataset)[0],i=Number(el.dataset[key]),focus=el===document.activeElement;
    const board=el.closest("#aoBoards>div");
    const index=board?[...$("aoBoards").children].indexOf(board):0;
    if(key==="aomode"){mode=i;reset();}
    if(key==="aoreset")reset();
    if(key==="aozoom")zoom=!zoom;
    if(key==="aoonly")only=!only;
    if(key==="aocell"||key==="aosize"){
      if(mode===3)a=i;
      else if(i===a)[a,b]=[b,a];
      else if(i!==b){a=b;b=i;}
    }
    draw();
    if(focus)(board?$("aoBoards").children[index]:panel).querySelector('[data-'+key+'="'+i+'"]')?.focus({preventScroll:true});
  });
  reset();draw();
}

const totalViews=new Map([
  ["problem-6.2.5",7],["text-6.2-parts",8],["text-6.2-examples",9],
  ["problem-6.2.10",5],["text-6.2-k33",5],["text-6.2-kn",3],["text-6.2-parity",3],
  ["def-6.2-p267-2",2],["def-6.2-p267-3",3],["def-6.2-p267-6",1],
  ["text-6.2-totalstar",4],["text-6.2-forest",6],["text-6.2-totalorder",6],
  ["text-6.2-totaldense",6],["text-6.2-total8",6]
]);
function totalPanel(){
  return '<figure class="viz" id="totalPanel"><div id="totalViews" class="vizBar"></div>'+
    '<div id="totalWork"><div id="totalGraph"></div><div id="totalGrid"></div></div>'+
    '<div class="vizBar" id="totalPaint"></div><div id="totalResult" aria-live="polite"></div>'+
    '<figcaption id="totalHint"></figcaption></figure>';
}
function initTotal(id){
  const names=["K₂","K₃","K₄","K₅","K₆","K₃,₃","8 阶图","K₂(3)","K₃(4)","K₃(3)"];
  const ink=["var(--minor)","#007261","#ad3b20","#4151bd","#7f3599","#956100","#136489","#a82f61","#427122","#854939"];
  const panel=$("totalPanel"),edge=totalViews.get(id)>=7,kind=edge?"边染色":"全染色";
  let mode=totalViews.get(id),selected=0;
  $("totalViews").innerHTML='<strong>'+kind+'</strong>'+names.map((s,i)=>edge===(i>=7)?pairButton("tableview",i,s,i===mode):"").join("");
  function picture(a,n){
    const coords=Array.from({length:n},(_,i)=>{
      if(mode===5)return [i<3?42:318,40+138*(i%3)];
      const angle=2*Math.PI*i/n-(n===2?Math.PI/2:0);
      return [180+152*Math.sin(angle),180-152*Math.cos(angle)];
    });
    let dim="",lit="",labels="",count=0,vertices=0;
    const degrees=Array(n).fill(0);
    a.forEach((row,i)=>{
      const [x,y]=coords[i];
      row.forEach((c,j)=>{
        if(j>=i||!c)return;
        const [u,v]=coords[j],active=!selected||selected===c;
        degrees[i]++;degrees[j]++;
        const p='<path d="M'+x+' '+y+'L'+u+' '+v+'" stroke="'+(active?ink[c]:"var(--border)")+
          '" stroke-width="'+(active?selected?6:n>8?2.6:4:1.5)+'"/>';
        if(active){lit+=p;count++}else dim+=p;
      });
      const c=row[i],active=c&&(!selected||c===selected);
      if(active)vertices++;
      labels+='<g transform="translate('+x+' '+y+')"><circle r="'+(n>9?16:18)+'" fill="'+(active?ink[c]:"var(--surface)")+
        '" stroke="'+(active?"var(--surface)":selected?"var(--minor)":"var(--ink)")+'"/><text fill="'+(active?"white":"var(--ink)")+'">'+i+'</text></g>';
    });
    $("totalGraph").innerHTML='<svg role="img" aria-label="'+names[mode]+' · '+kind+(selected?" · 颜色 "+selected:"")+
      '" viewBox="0 0 360 360">'+dim+lit+labels+'</svg>';
    const extra=edge&&selected?"　"+(2*count===n?"完备匹配":"匹配"):"";
    const totals=selected?"颜色 "+selected:"最大度 "+Math.max(...degrees)+"　颜色数 "+Math.max(...a.flat());
    $("totalResult").textContent=totals+(!edge||!selected?"　"+(selected?vertices:n)+" 个顶点":"")+"　"+count+" 条边"+extra;
  }
  function draw(){
    const a=db.totalTables[mode],n=a.length,k=Math.max(...a.flat());
    const make=(c,label,diag)=>'<button style="--pen:'+ink[c]+'" data-paint="'+c+'" aria-label="'+label+
      '颜色 '+c+'" aria-pressed="'+(selected===c)+'"'+(diag?' class="diag"':'')+'>'+c+'</button>';
    panel.querySelectorAll("[data-tableview]").forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.tableview===mode)));
    let h='<table aria-label="'+names[mode]+' · '+kind+'"><thead><tr><th></th>'+a.map((_,i)=>'<th scope="col">'+i+'</th>').join("")+'</tr></thead><tbody>';
    a.forEach((row,i)=>{
      h+='<tr><th scope="row">'+i+'</th>'+row.map((c,j)=>'<td>'+(c?make(c,(i===j?"顶点 "+i:"边 "+i+"–"+j)+"　",i===j):"")+'</td>').join("")+'</tr>';
    });
    $("totalGrid").innerHTML=h+'</tbody></table>';
    $("totalPaint").innerHTML='<span>按颜色查看</span>'+pairButton("paint",0,"全部",!selected)+
      Array.from({length:k},(_,i)=>make(i+1,"",false)).join("");
    $("totalHint").textContent=(edge?"每行中出现的颜色互不相同。表中空格表示没有相应的边。":"对角线上的数字是顶点的颜色，其余数字是相应边的颜色。")+
      (edge?"点选带颜色的格子，可在图中查看相应的匹配。":"点选带颜色的格子，可在图中查看同色的顶点和边。");
    picture(a,n);
  }
  panel.onclick=e=>{
    const b=e.target.closest("button");
    if(!b)return;
    if(b.hasAttribute("data-tableview")){mode=+b.dataset.tableview;selected=0;draw();return}
    const c=+b.dataset.paint;
    selected=c===selected?0:c;
    panel.querySelectorAll("[data-paint]").forEach(x=>x.setAttribute("aria-pressed",String(+x.dataset.paint===selected)));
    picture(db.totalTables[mode],db.totalTables[mode].length);
  };
  draw();
}

const vizingViews=new Map([
  ...["thm-6.2.2","eq-6.2.3","text-6.2-available","text-6.2-fan","text-6.2-rotate","text-6.2-figure68"].map(k=>[k,0]),
  ...["text-6.2-multi","text-6.2-figure611","def-6.2-p267-4","def-6.2-p267-5","problem-6.2.7"].map(k=>[k,1])
]);
function vizingPanel(){
  return '<figure id="vizingPanel" class="viz"><div id="vizingViews" class="vizBar"></div>'+
    '<div id="vizingWork"><div id="vizingPlot"></div><div id="vizingProof"></div></div>'+
    '<div id="vizingSteps" class="vizBar"></div><div id="vizingApply" aria-live="polite"></div><figcaption id="vizingHint"></figcaption></figure>';
}
function initVizing(id){
  const {edges,steps,bundles}=db.fan,names=["图 6.8 的换色方法","图 6.11"],btn=pairButton;
  const ink=["var(--minor)","#007261","#af3b21","#4151bd","#7f3599","#956100","#175d89","#aa365e",
    "#447323","#754634","#1b7493","#624ac3","#a92c33","#1d6b42","#923888","#384566"];
  let view=vizingViews.get(id),stage=0,m=4;
  const y=i=>"y"+"₀₁₂₃₄"[i],at=(x,y)=>' transform="translate('+x+' '+y+')"';
  const mark=(x,y,c)=>'<g'+at(x,y)+'><circle r="14" fill="'+ink[c]+'"/><text>'+c+'</text></g>';
  const node=(x,y,s,on)=>'<g'+at(x,y)+'><circle r="'+(s?17:9)+'" fill="var(--surface)" stroke="'+
    (on?"var(--accent)":"var(--minor)")+'" stroke-width="'+(on?4:2)+'"/><text class="name">'+s+'</text></g>';
  function picture(box,body){
    $("vizingPlot").innerHTML='<svg role="img" aria-label="'+names[view]+'" viewBox="'+box+'">'+body+'</svg>';
  }
  function rotate(){
    const row=steps[stage],done=stage===steps.length-1,idx=Math.min(4,stage),v=y(idx);
    const missing=x=>[1,2,3,4,5].filter(c=>!edges.some((e,i)=>e.includes(x)&&row[i]===c));
    const a=missing(0),b=missing(idx+1),both=a.filter(i=>b.includes(i));
    const pos=[[26,146],...Array.from({length:10},(_,i)=>[i<5?222:335,24+(i%5)*61])];
    let lines="",labels="";
    edges.forEach(([u,v],i)=>{
      const [x,z]=pos[u],[r,s]=pos[v],c=row[i],t=i<5 ? .67 : .5;
      lines+='<path d="M'+x+' '+z+'L'+r+' '+s+'" stroke="'+ink[c]+'" stroke-width="'+
        (stage<4&&i===stage+1?7:4)+'"'+(c?'':' stroke-dasharray="7 6"')+'/>';
      if(c)labels+=mark(x+(r-x)*t,z+(s-z)*t,c);
    });
    picture("0 0 352 292",lines+labels+pos.map(([x,z],i)=>node(x,z,i===0?"x":i<6?y(i-1):"",!done&&(!i||i===stage+1))).join(""));
    const colorRow=(s,cs,empty="无")=>'<div><span>'+s+'</span><strong>'+(cs.map(i=>'<b style="--pen:'+ink[i]+'">'+i+'</b>').join("")||empty)+'</strong></div>';
    $("vizingProof").innerHTML='<h4>'+(done?"完成染色":stage?"换色 "+stage+" 次":"初始染色")+'</h4>'+
      colorRow("未染色的边",[],done?"无":"x"+v)+colorRow("x 未出现的颜色",a)+
      colorRow(v+" 未出现的颜色",b)+colorRow("两点都缺的颜色",both);
    $("vizingSteps").innerHTML='<button data-turn="-1"'+(!stage?' disabled':'')+'>上一步</button>'+
      '<button data-turn="0">重新开始</button><button data-turn="1"'+(done?' disabled':'')+'>下一步</button>';
    $("vizingApply").textContent=done?"所有边均已染色，最大度与边色数均为 5。":stage===4?"给 xy₄ 染颜色 5。":
      "把颜色 "+row[stage+1]+" 从 x"+y(stage+1)+" 移到 x"+v+"。";
    $("vizingHint").textContent="虚线表示未染色的边，数字表示颜色。";
  }
  function triangle(){
    const groups=bundles[m-1],points=[[200,25],[62,265],[338,265]];
    let lines="",labels="";
    groups.forEach((colors,i)=>{
      const [x,y]=points[i],[u,v]=points[(i+1)%3],dx=u-x,dy=v-y,len=Math.hypot(dx,dy);
      colors.forEach((c,j)=>{
        const t=(j-Math.max((m-1)/2,m-2))*34,px=(x+u)/2,py=(v+y)/2,ex=t*dy/len,ey=-t*dx/len;
        lines+='<path d="M'+x+' '+y+'Q'+(px+2*ex)+' '+(py+2*ey)+' '+u+' '+v+'" stroke="'+ink[c]+'" stroke-width="4" fill="none"/>';
        labels+=mark(px+ex,py+ey,c);
      });
    });
    picture("0 0 400 390",lines+labels+points.map(([x,y])=>node(x,y,"",true)).join(""));
    $("vizingProof").innerHTML='<h4>μ = '+m+'</h4><div>边数 ε<strong>3μ = '+3*m+'</strong></div>'+
      '<div>最大度 Δ<strong>2μ = '+2*m+'</strong></div><div>边色数 χ′<strong>3μ = '+3*m+'</strong></div>';
    $("vizingSteps").innerHTML='<span>每对顶点之间的边数 μ</span>'+bundles.map((_,i)=>btn("mu",i+1,i+1,m===i+1)).join("");
    $("vizingApply").textContent="χ′ = Δ + μ = 3Δ / 2 = "+3*m;
    $("vizingHint").textContent="任意两条边都有公共端点，不能染同一种颜色。";
  }
  function render(){
    $("vizingViews").innerHTML=names.map((t,i)=>btn("fan",i,t,view===i)).join("");
    if(view)triangle();else rotate();
  }
  $("vizingPanel").onclick=e=>{
    const target=e.target.closest("button");
    if(!target)return;
    const [key,val]=Object.entries(target.dataset)[0],focus=target===document.activeElement;
    if(key==="turn")stage=+val?stage+(+val):0;
    if(key==="fan")view=+val;
    if(key==="mu")m=+val;
    render();
    if(focus){
      const b=$("vizingPanel").querySelector('[data-'+key+'="'+val+'"]');
      (b.disabled?$("vizingSteps").querySelector('[data-turn="0"]'):b).focus({preventScroll:true});
    }
  };
  render();
}

const edgeViews=new Map([["text-6.2-figure67",0],["def-6.2-p262-1",0],["def-6.2-p263-2",1],
  ["text-6.2-classes",1],["text-6.2-first",1],["problem-6.2.2",1],["text-6.2-vacuous",1],
  ["text-6.2-week",2],["text-6.2-timetable",2],["thm-6.2.1",2]]);
function edgePenPanel(){
  return '<figure id="edgePen" class="viz"><div id="penViews" class="vizBar"></div>'+
    '<div id="penBody"></div><div id="penTotals" aria-live="polite"></div><figcaption id="penHint"></figcaption></figure>';
}
function initEdgePen(id){
  const panel=$("edgePen"),names=["五边形","Petersen 图","排课"],btn=pairButton;
  const {pens,turns}=db.edgeColors,ink=["","#007660","#ad431e","#374fbc","#813e99"];
  const badge=i=>'<b style="--pen:'+ink[i]+'">'+i+'</b>';
  const x=i=>"x"+"₁₂₃"[i],y=i=>"y"+"₁₂₃₄"[i];
  let mode=edgeViews.get(id),pick=0;
  function graph(){
    const n=mode?10:5,cs=pens[mode],edges=db.colors[mode].edges;
    const points=Array.from({length:n},(_,i)=>{
      const angle=2*Math.PI*i/5,r=i<5?176:97;
      return [200+r*Math.sin(angle),200-r*Math.cos(angle)];
    });
    let lines="",labels="";
    edges.forEach(([i,j],e)=>{
      const c=cs[e],faded=pick&&c!==pick,[a,b]=points[i],[u,v]=points[j],t=i<5 ? .5 : j-i===2 ? .22 : .78;
      const pos="translate("+(a+t*(u-a))+" "+(b+t*(v-b))+")";
      lines+='<path d="M'+a+' '+b+' L'+u+' '+v+'" stroke="'+(faded?"var(--border)":ink[c])+
        '" stroke-width="'+(faded?2:pick?7:5)+'"/>';
      if(!faded)labels+='<g data-pen="'+c+'" transform="'+pos+'"><circle r="14" fill="'+ink[c]+'"/><text>'+c+'</text></g>';
    });
    const dots=points.map(([a,b],i)=>{
      const active=!pick||edges.some((e,j)=>cs[j]===pick&&e.includes(i));
      return '<circle cx="'+a+'" cy="'+b+'" r="10" fill="var(--surface)" stroke="'+
        (active?"var(--ink)":"var(--border)")+'" stroke-width="3"/>';
    }).join("");
    return '<svg role="img" aria-label="'+names[mode]+' · '+(pick?"颜色 "+pick:"所有颜色")+
      '" viewBox="0 0 400 366">'+lines+dots+labels+'</svg>';
  }
  function table(){
    const head=turns[0].map((_,j)=>'<th scope="col">'+y(j)+'</th>').join("");
    const row=turns.map((r,i)=>'<tr><th scope="row">'+x(i)+'</th>'+r.map(a=>'<td>'+
      (a.map(c=>'<button aria-label="第 '+c+' 时段" data-pen="'+c+'"'+(pick&&pick!==c?' class="muted"':'')+'>'+badge(c)+'</button>').join("")||"–")+
      '</td>').join("")+'<td>'+r.flat().length+'</td></tr>').join("");
    const foot=turns[0].map((_,j)=>'<td>'+turns.flatMap(r=>r[j]).length+'</td>').join("");
    return '<table aria-label="排课"><thead><tr><th>教师<br>课程</th>'+head+'<th>合计</th></tr></thead><tbody>'+row+
      '</tbody><tfoot><tr><th>合计</th>'+foot+'<td>'+turns.flat(2).length+'</td></tr></tfoot></table>';
  }
  function render(){
    const week=mode===2,cs=week?turns.flat(2):pens[mode],k=Math.max(...cs);
    $("penViews").innerHTML=names.map((t,i)=>btn("pens",i,t,i===mode)).join("");
    const list=Array.from({length:k},(_,i)=>{
      const c=i+1,items=[];
      if(week)turns.forEach((r,a)=>r.forEach((ls,b)=>{if(ls.includes(c))items.push(x(a)+"–"+y(b))}));
      const title=week?items.join("　"):"匹配边数　"+cs.filter(q=>q===c).length;
      return btn("pen",c,badge(c)+'<span>'+title+'</span>',pick===c);
    });
    $("penBody").innerHTML='<div id="penView">'+(week?table():graph())+'</div>'+
      '<div id="penList" class="vizBar">'+btn("pen",0,week?"全部时段":"所有颜色",pick===0)+list.join("")+'</div>';
    $("penTotals").textContent=week?(pick?"第 "+pick+" 时段　":"")+"课时数　"+cs.filter(i=>!pick||i===pick).length:
      "最大度 Δ = "+(mode+2)+"　　 边色数 χ′ = "+k;
    $("penHint").textContent=week?"格内的数字是上课时段。每行代表一位教师，每列代表一门课程。同一时段在每行和每列中至多出现一次。":
      "选择一种颜色，查看相应的匹配。边上的数字表示颜色。";
  }
  panel.onclick=e=>{
    const b=e.target.closest("[data-pens],[data-pen]");
    if(!b)return;
    const tab=b.hasAttribute("data-pens");
    if(tab){mode=+b.dataset.pens;pick=0}else pick=+b.dataset.pen;
    render();
    panel.querySelector(tab?'#penViews [aria-pressed=true]':'#penList [aria-pressed=true]').focus({preventScroll:true});
  };
  render();
}

const diagonalViews=new Set(["problem-6.1.9","text-6.1-threeways","text-6.1-fivestar","text-6.1-diagonals"]);
function diagonalPanel(){
  return '<figure id="diagonalPanel" class="viz"><div id="diagTabs" class="vizBar"></div>'+
    '<div id="diagPair" aria-live="polite"></div><div id="diagSteps" class="vizBar"></div>'+
    '<div id="diagWhy"></div><figcaption>圆内的数字表示颜色。两条重边分别画出。</figcaption></figure>';
}
function initDiagonals(id){
  const panel=$("diagonalPanel"),{points,edges,rows}=db.diagonals,btn=pairButton;
  const sets=[rows,rows.filter(r=>r[0]===r[2]),rows.filter(r=>r[1]===r[3])];
  let mode=id==="text-6.1-diagonals"?0:1,step=0;
  function picture(r,fuse){
    const p=points.map(v=>v.slice()),i=mode-1,j=mode+1,letters="abcduv".split("");
    if(fuse){
      if(mode===1){p[0]=[155,125];p[1]=[42,43];p[3]=[268,43]}
      else p[1]=[155,62];
      p[j]=p[i];letters[i]+=letters[j];
    }
    const paths=edges.map(([a,b],n)=>{
      const [x,y]=p[a],[u,v]=p[b],curve=fuse&&n<4;
      const bend=curve?"Q"+((x+u)/2+(y-v)*.29)+","+((y+v)/2+(u-x)*.29):"L";
      return '<path d="M'+x+','+y+bend+' '+u+','+v+'"'+(mode===1&&n>=4?' class="heavy"':'')+'/>';
    }).join("");
    const dots=p.map(([x,y],v)=>{
      if(fuse&&v===j)return "";
      const focus=mode&&(v===i||v===j);
      const label=(v===4||v===5)?32:(v===3&&!fuse)?32:-29;
      return '<g transform="translate('+x+' '+y+')">'+(focus?'<circle class="ring" r="21"/>':"")+
        '<circle r="17" fill="'+["","#006b5a","#a3441a","#4058ac"][r[v]]+'"/><text>'+r[v]+
        '</text><text class="name" y="'+label+'">'+letters[v]+'</text></g>';
    }).join("");
    const title=fuse?"合并后":"原图",aria=letters.map((s,v)=>fuse&&v===j?"":s+" "+r[v]).filter(Boolean).join("、");
    return '<div><svg role="img" aria-label="'+title+'　'+aria+'" viewBox="0 -14 310 310">'+paths+dots+'</svg><b>'+title+'</b></div>';
  }
  function render(){
    const group=sets[mode],n=group.length,r=group[step];
    $("diagTabs").innerHTML=["原图","合并 a 与 c","合并 b 与 d"].map((t,i)=>btn("diag",i,t+" · "+sets[i].length,mode===i)).join("");
    $("diagPair").innerHTML=picture(r,false)+(mode?picture(r,true):"");
    $("diagSteps").innerHTML=btn("shift",-1,"上一种")+'<select id="diagSelect" aria-label="方案">'+
      group.map((row,k)=>'<option value="'+k+'"'+(k===step?" selected":"")+'>'+row.join(" · ")+'</option>').join("")+
      '</select>'+btn("shift",1,"下一种")+'<span>第 '+(step+1)+' 种，共 '+n+' 种</span>';
    $("diagWhy").textContent=mode===1?"合并后，加粗的三条边构成三角形。":mode===2?
      "没有长为 3 的路连接这两点，合并后仍不含三角形。":"";
  }
  panel.onclick=e=>{
    const b=e.target.closest("button");
    if(!b)return;
    if(b.hasAttribute("data-diag")){mode=+b.dataset.diag;step=0}
    else{const n=sets[mode].length;step=(step+n+(+b.dataset.shift))%n}
    render();
    const k=b.hasAttribute("data-diag")?"diag":"shift";
    panel.querySelector('[data-'+k+'="'+b.dataset[k]+'"]').focus({preventScroll:true});
  };
  $("diagSteps").onchange=e=>{
    step=+e.target.value;
    render();
    $("diagSelect").focus({preventScroll:true});
  };
  render();
}

const countViews=new Set(["def-6.1-p262-1","problem-6.1.10","text-6.1-square","text-6.1-contract","text-6.1-tree","text-6.1-casestable"]);
function chromaPanel(){
  return '<figure class="viz" id="chromaPanel"><div class="vizBar" id="countPalette"></div>'+
    '<div class="vizBar" id="countViews"></div><div id="countPictures" aria-live="polite"></div>'+
    '<div class="vizBar" id="countSwitch"></div><div id="countEquation"></div>'+
    '<figcaption id="countComment"></figcaption></figure>';
}
function initChromaPanel(id){
  let k=id==="text-6.1-tree"?2:3,mode=0,step=0;
  const panel=$("chromaPanel"),btn=pairButton;
  const colors=["","#006b5a","#a3441a","#4058ac","#942767","#735500"];
  const picture=(title,tuple,close)=>{
    const a=tuple.length===3?[[70,121],[18,19],[122,19]]:[[18,121],[18,19],[122,19],[122,121]];
    const chain=a.map(v=>v.join(",")).join(" ");
    return '<div><svg viewBox="0 0 140 140" role="img" aria-label="'+title+'　'+tuple.join("、")+'">'+
      '<polyline points="'+chain+(close?" "+a[0].join(","):"")+'"/>'+
      (!close?'<line x1="18" x2="122" y1="121" y2="121"/>':"")+
      a.map(([x,y],i)=>'<g transform="translate('+x+' '+y+')"><circle fill="'+colors[tuple[i]]+'" r="15"/>'+
        '<text>'+tuple[i]+'</text></g>').join("")+'</svg><span>'+title+'</span></div>';
  };
  function draw(){
    const all=db.pathColors[k-1],groups=[all,all.filter(r=>r[0]!==r[3]),all.filter(r=>r[0]===r[3])];
    const rows=groups[mode],n=rows.length,r=rows[step];
    $("countPalette").innerHTML='<span>颜色数</span>'+[1,2,3,4,5].map(i=>btn("k",i,i,i===k)).join("");
    $("countViews").innerHTML=["删边后的路","首尾异色","首尾同色"].map((s,i)=>
      btn("tab",i,s+" · "+groups[i].length,mode===i)).join("");
    $("countEquation").textContent="π"+("₀₁₂₃₄₅"[k])+"(C₄) = "+all.length+" − "+groups[2].length+" = "+groups[1].length;
    if(!r){
      $("countPictures").innerHTML="<span>没有这样的染色。</span>";
      $("countSwitch").innerHTML="";
      $("countComment").textContent="";
      return;
    }
    const closed=r[0]!==r[3],name=closed?"补回边得到四边形":"合并首尾得到三角形";
    $("countPictures").innerHTML=picture("删边后的路",r,false)+'<b aria-hidden="true">→</b>'+
      picture(name,closed?r:r.slice(0,3),true);
    $("countSwitch").innerHTML=btn("pos",(step+n-1)%n,"上一种")+
      '<select id="countPick" aria-label="方案">'+rows.map((v,i)=>'<option value="'+i+'"'+
        (i===step?' selected':'')+'>'+v.join(" · ")+'</option>').join("")+'</select>'+
      btn("pos",(step+1)%n,"下一种")+'<span>第 '+(step+1)+' 种，共 '+n+' 种</span>';
    $("countComment").textContent="虚线表示删去的边。圆内的数字表示颜色。"+
      (closed?"颜色不同，可以补回这条边。":"颜色相同，可以合并两端点。");
  }
  panel.onchange=e=>{
    if(e.target.id!=="countPick")return;
    step=+e.target.value;
    draw();
    $("countPick").focus({preventScroll:true});
  };
  panel.onclick=e=>{
    const b=e.target.closest("button");if(!b)return;
    const d=b.dataset;
    if(d.k!=null){k=+d.k;step=0;}
    if(d.tab!=null){mode=+d.tab;step=0;}
    if(d.pos!=null)step=+d.pos;
    draw();
    if(!e.detail){
      const group=d.k!=null?"countPalette":d.tab!=null?"countViews":"countSwitch";
      const next=group==="countSwitch"?[...$(group).querySelectorAll("button")].find(x=>x.textContent===b.textContent)
        :$(group).querySelector('[aria-pressed=true]');
      next?.focus({preventScroll:true});
    }
  };
  draw();
}

function kempePanel(){
  return '<figure class="viz" id="kempePanel"><div class="vizBar" id="kempeModes"></div>'+
    '<div id="kempeWork"><div id="kempePlot"></div><div id="kempeStudy" aria-live="polite"></div></div>'+
    '<div id="kempePairs" class="vizBar"></div><figcaption>圆内的数字表示颜色。点选任意两个邻点，查看相应的双色连通分支。</figcaption></figure>';
}
function initKempe(){
  const {edges,points,initial,finished}=db.kempe,panel=$("kempePanel");
  const btn=pairButton,nb=[1,2,3,4,5],names=["u","u₁","u₂","u₃","u₄","u₅","a","b","c","d"];
  let step=0,pair=[],pending=0;
  function draw(){
    const colors=step===3?[0,...finished.slice(1)]:step===4?finished:initial;
    const comp=new Set(pair.slice(0,1));
    if(pair.length===2){
      for(const i of comp)for(const [a,b] of edges){
        const j=a===i?b:b===i?a:-1;
        if(pair.includes(initial[j]))comp.add(j);
      }
    }
    const joined=comp.has(pair[1]),active=pair.length===2&&step!==4;
    $("kempeModes").innerHTML=["邻点的颜色","颜色 1 和 4","颜色 2 和 3","交换颜色","给 u 染色"]
      .map((s,i)=>btn("step",i,s,i===step)).join("");
    $("kempePairs").innerHTML=nb.map(i=>btn("neighbor",i,names[i],pair.includes(i)||pending===i)).join("");
    const lines=edges.map(([i,j])=>{
      const strong=active?comp.has(i)&&comp.has(j):!i;
      return '<path d="M'+points[i].join(" ")+' L'+points[j].join(" ")+'" class="'+(strong?'on':'')+'"/>';
    }).join("");
    const dots=points.map(([x,y],i)=>{
      const ring=pending&&i===pending||active&&comp.has(i)||step===4&&!i;
      const pick=nb.includes(i)?' data-vertex="'+i+'"':'';
      return '<g transform="translate('+x+' '+y+')" class="paint'+colors[i]+(ring?' chosen':'')+
        (active&&!pair.includes(colors[i])?' faint':'')+'"'+pick+'><title>'+names[i]+'　'+(colors[i]||'未染色')+
        '</title>'+(ring?'<circle class="ring" r="17"/>':'')+'<circle r="13"/><text>'+(colors[i]||'u')+
        '</text>'+(i?'<text class="label" x="'+(x>150?25:x<150?-25:28)+'" y="'+(i===2?-1:2)+'">'+names[i]+'</text>':'')+'</g>';
    }).join("");
    $("kempePlot").innerHTML='<svg role="img" aria-label="双色连通分支" viewBox="0 0 300 289">'+lines+dots+'</svg>';
    const a=pair.map(i=>names[i]).join("、"),c=[...comp].map(i=>names[i]).join("、");
    const title=["u₁、u₂、u₃、u₄、u₅","u₁ − a − b − u₄","u₂ − c − d","2 ↔ 3","u → 2"][step]||a;
    const note=[
      "中心顶点还没有可用颜色。","两点在同一个连通分支中。","只交换含 u₂ 的连通分支中的颜色。",
      "现在 u₂ 和 u₃ 都染颜色 3。","已给 u 染颜色 2。"
    ][step]||(joined?"两点在同一个连通分支中。":"两点不在同一个连通分支中。");
    $("kempeStudy").innerHTML='<strong>'+(pending?names[pending]:title)+'</strong><div>'+
      (pending?'再选一个邻点。':note)+'</div>'+(step===5&&active?'<div>'+names[pair[0]]+' 所在分支<br>'+c+'</div>':'')+
      '<div class="kempeRow">'+nb.map(i=>'<span>'+names[i]+'<b class="paint'+colors[i]+'">'+colors[i]+'</b></span>').join("")+'</div>';
  }
  panel.onclick=e=>{
    const el=e.target.closest("button,[data-vertex]");if(!el)return;
    const d=el.dataset,i=+(d.vertex||d.neighbor);
    if(d.step!=null){
      step=+d.step;
      pair=step===1?[1,4]:[2,3].includes(step)?[2,3]:[];
      pending=0;
    }else if(i){
      step=5;
      if(pending&&pending!==i){pair=[pending,i];pending=0;}
      else{pair=[];pending=pending===i?0:i;if(!pending)step=0;}
    }
    draw();
    if(!e.detail)panel.querySelector(i?'button[data-neighbor="'+i+'"]':'button[data-step="'+step+'"]')?.focus({preventScroll:true});
  };
  draw();
}

function monotonePanel(){
  return '<figure class="viz" id="monotonePanel"><div class="vizBar" id="monoSize"></div>'+
    '<div id="monoScroll"><div id="monoSeq"></div></div><div id="monoChoices" class="vizBar"></div>'+
    '<div id="monoProof" aria-live="polite"></div><figcaption id="monoCaption"></figcaption></figure>';
}
function initMonotone(id){
  const panel=$("monotonePanel"),btn=pairButton;
  let m=3,n=3,extra=id==="ex-6.1.4",dir=1,first=-1,seq=[];
  const reversed=id==="text-6.1-order";
  if(reversed)m=1;
  function start(){
    seq=db.kempe.blocks[m-1][n-1].slice();
    if(extra)seq.push(m*n+1);
    first=-1;
    draw();
  }
  function longest(d){
    const rows=[];
    let best=[];
    seq.forEach((x,i)=>{
      let p=[];
      for(let j=0;j<i;j++)if((x-seq[j])*d>0&&rows[j].length>p.length)p=rows[j];
      rows.push([...p,i]);
      if(p.length+1>best.length)best=rows[i];
    });
    return best;
  }
  function draw(){
    const choose=(l,k)=>'<label>'+l+' <select data-size="'+l+'">'+[1,2,3,4,5].map(i=>
      '<option'+(k===i?' selected':'')+'>'+i+'</option>').join("")+'</select></label>';
    const inc=longest(1),dec=longest(-1),row=dir===1?inc:dec;
    $("monoSize").innerHTML=choose("m",m)+choose("n",n)+btn("size-mode",0,"分组逆序",!extra)+
      btn("size-mode",1,"添一项",extra)+btn("reset",0,"从头开始");
    $("monoChoices").innerHTML=btn("direction",1,"递增子序列 · "+inc.length,dir===1)+
      btn("direction",-1,"递减子序列 · "+dec.length,dir===-1);
    $("monoSeq").style.setProperty("--count",seq.length);
    $("monoSeq").innerHTML=seq.map((x,i)=>'<button data-at="'+i+'" class="'+(row.includes(i)?"inSeq":"")+
      '" aria-label="第 '+(i+1)+' 项，数值 '+x+'" aria-pressed="'+(first===i)+'">'+
      '<span style="height:'+Math.round(18+112*x/seq.length)+'px"><b>'+x+'</b></span><small>'+(i+1)+'</small></button>').join("");
    const index=row.map(i=>i+1),val=row.map(i=>seq[i]),bound=(dir===1?m:n)+1;
    $("monoProof").innerHTML='<div>下标　'+index.join(" &lt; ")+'</div><div>数值　'+val.join(dir===1?" &lt; ":" &gt; ")+
      '</div><strong>最长'+(dir===1?"递增":"递减")+'子序列有 '+row.length+' 项'+
      (row.length>=bound?"，达到 "+(dir===1?"m+1":"n+1")+" 项的要求。":"。")+'</strong>';
    $("monoCaption").textContent=(first<0?"先后选取两项可交换它们的位置。":"已选第 "+(first+1)+" 项，再选一项交换位置。")+
      "柱下的数字是下标。";
  }
  panel.onchange=e=>{
    const key=e.target.dataset.size;if(!key)return;
    if(key==="m")m=+e.target.value;else n=+e.target.value;
    start();
    panel.querySelector('[data-size="'+key+'"]').focus({preventScroll:true});
  };
  panel.onclick=e=>{
    const el=e.target.closest("button");if(!el)return;
    const d=el.dataset;
    if(d.at!=null){
      const i=+d.at;
      if(first<0)first=i;
      else{[seq[i],seq[first]]=[seq[first],seq[i]];first=-1;}
      draw();
    }else if(d.direction!=null){dir=+d.direction;draw();}
    else{if(d.sizeMode!=null)extra=!!+d.sizeMode;start();}
    if(!e.detail){
      const key=[...el.attributes].find(a=>a.name.startsWith("data-"));
      if(key)panel.querySelector('['+key.name+'="'+key.value+'"]')?.focus({preventScroll:true});
    }
  };
  if(reversed)dir=-1;
  start();
}

function hajosPanel(){
  return '<figure class="viz" id="hajosPanel"><div class="vizBar" id="hajosViews"></div>'+
    '<div id="hajosWork"><div id="hajosPlot"></div><div id="hajosProof" aria-live="polite"></div></div>'+
    '<div id="hajosActions" class="vizBar"></div><figcaption id="hajosNote"></figcaption></figure>';
}
function initHajos(){
  const panel=$("hajosPanel"),{colors,cases}=db.hajos;
  const rows=cases.slice().sort((a,b)=>a[5]-b[5]),n=rows.length,groups="ABCDE";
  const b=pairButton;
  const xy=colors.map((_,i)=>[164+122*Math.sin(i*.4*Math.PI),166-122*Math.cos(i*.4*Math.PI)]);
  let step=0,view=1;
  function draw(){
    const a=rows[step],total=a[5];
    $("hajosViews").innerHTML=b("view",0,"13 染色",!view)+b("view",1,"选取 13 个顶点",!!view);
    const links=xy.map(([x,y],i)=>{
      const j=(i+1)%5,[u,v]=xy[j],t=a[i]*a[j];
      return '<path d="M'+x+' '+y+' L'+u+' '+v+'" class="'+(view&&!t?'zero':'')+'"/>'+
        (view?'<g transform="translate('+(x+u)/2+' '+(y+v)/2+')"><circle r="15"/><text>'+t+'</text></g>':'');
    }).join("");
    const dots=xy.map(([x,y],i)=>{
      const marks=colors[i].map((c,j)=>{
        const on=!view||j<a[i],u=Math.round(Math.sin(j*.4*Math.PI)*26),v=-Math.round(Math.cos(j*.4*Math.PI)*26);
        return '<g transform="translate('+u+' '+v+')" class="'+(on?'on':'')+'"><circle r="11"/>'+
          (view?'':'<text>'+c+'</text>')+'</g>';
      }).join("");
      return '<g transform="translate('+x+' '+y+')"><circle class="group" r="40"/><text>'+groups[i]+'</text>'+marks+'</g>';
    }).join("");
    $("hajosPlot").innerHTML='<svg role="img" aria-label="'+(view?'各组所选顶点及不相邻的顶点对':'13 染色')+
      '" viewBox="0 0 328 313">'+links+dots+'</svg>';
    const proof=$("hajosProof"),tools=$("hajosActions");
    tools.hidden=!view;
    if(view){
      const products=colors.map((_,i)=>a[i]*a[(i+1)%5]);
      proof.innerHTML='<strong>不相邻的顶点对</strong><div>'+products.join(' + ')+' = '+total+
        '</div><div>可插入的顶点　25 − 13 = 12</div><b>'+total+' &gt; 12</b>';
      tools.innerHTML=b("case",0,"最少")+b("case",(step+n-1)%n,"上一组")+
        '<label><select id="hajosPick" aria-label="各组所选顶点数">'+rows.map((r,i)=>
          '<option value="'+i+'">'+r.slice(0,5).join(' · ')+'</option>').join('')+'</select></label>'+
        b("case",(step+1)%n,"下一组")+b("case",n-1,"最多");
      $("hajosPick").value=step;
      $("hajosPick").onchange=e=>{step=+e.target.value;draw();$("hajosPick").focus({preventScroll:true});};
    }else{
      tools.replaceChildren();
      proof.innerHTML='<strong>13 染色</strong><div>每个颜色类至多有 2 个顶点。</div><div>χ ≥ ⌈25/2⌉ = 13</div>';
    }
    $("hajosNote").textContent=(view?'图中用线段连接彼此不连边的两组。线段旁的数是从这两组中各取一个选中顶点的取法数。按不相邻顶点对的个数从少到多排列。':'数字表示颜色。每种颜色最多用两次，染同色的两点分属相邻的两组。');
  }
  panel.onclick=e=>{
    const btn=e.target.closest("button");if(!btn)return;
    if(btn.dataset.case!=null)step=+btn.dataset.case;
    if(btn.dataset.view!=null)view=+btn.dataset.view;
    draw();
    if(!e.detail)[...panel.querySelectorAll("button")].find(el=>el.textContent===btn.textContent)?.focus({preventScroll:true});
  };
  draw();
}

const colorViews={
  "def-6.1-p255-1":[0,0],"def-6.1-p255-2":[1,0],"def-6.1-p255-3":[1,4],"def-6.1-p256-1":[0,0],
  "text-6.1-figure61":[0,0],"text-6.1-classes":[1,0],"text-6.1-basic":[0,0],"ex-6.1.1":[1,0],
  "def-6.1-p256-2":[2,2],"def-6.1-p256-3":[3,1],"def-6.1-p256-4":[2,0],
  "text-6.1-delete":[2,2],"text-6.1-reject":[3,4],"problem-6.1.2":[2,2],
  "algorithm-6.1-greedy":[2,1],"text-6.1-figure64":[2,0],"text-6.1-figure65":[2,3],
  "text-6.1-far":[2,5],"text-6.1-force":[2,5],"text-6.1-minimum":[2,5],"text-6.1-regular":[3,1],
  "text-6.1-identify":[2,5],"thm-6.1.3":[2,1],"thm-6.1.2":[3,1]};
function colorPanel(){
  return '<figure class="viz" id="colorPanel"><div class="vizBar"><select id="colorExample" aria-label="选择图"></select>'+
    '<select id="colorMode" aria-label="染色方式"></select></div>'+
    '<div id="colorWork"><div id="colorDrawing"></div><div id="colorSide">'+
    '<div id="colorClasses"></div><div id="colorSummary" aria-live="polite"></div></div></div>'+
    '<div id="colorActions" class="vizBar"></div><figcaption id="colorNote"></figcaption></figure>';
}
function initColors(id){
  const panel=$("colorPanel"),sel=$("colorExample"),mode=$("colorMode");
  const examples=["图 6.1 · 五边形","图 6.1 · Petersen 图","图 6.2 · Grötzsch 图","图 6.2 · Chvátal 图"];
  const modes=["教材染色","最小可用颜色","删边后染色","到 z 的距离","自选颜色","轮换 3 种颜色"];
  const opts=(arr,valid=()=>true)=>arr.map((label,i)=>valid(i)?'<option value="'+i+'">'+label+'</option>':"").join("");
  const ring=(r,i)=>[162+r*Math.cos((.7-i*.4)*Math.PI),168+r*Math.sin((.7-i*.4)*Math.PI)];
  const pent=Array.from({length:5},(_,i)=>ring(142,i));
  const layouts=[pent,[...pent,...pent.map((_,i)=>ring(72,i))],
    [[297,124],[27,124],[204,226],[120,226],[162,95],[246,282],[78,282],[162,166],[231,144],[93,144],[162,24]],
    [[27,19],[297,19],[297,289],[27,289],[129,73],[195,73],[243,121],[243,187],[195,235],[129,235],[81,187],[81,121]]];
  const b=pairButton;
  let [f,m]=colorViews[id],v=0,step=0,omit=0,manual=[];
  const label=x=>(f===1?"y":"x")+String(x+1).replace(/\d/g,j=>"₀₁₂₃₄₅₆₇₈₉"[j]);
  const edgeName=e=>e.map(label).join("−");
  sel.innerHTML=opts(examples);
  function reset(){
    const data=db.colors[f],n=layouts[f].length;
    sel.value=f;
    mode.innerHTML=opts(modes,i=>[data.paper,data.greedy,data.without,data.layer,true,data.trials][i]);
    mode.value=m;
    step=id==="text-6.1-figure64"&&f===2?4:n;
    v=m===3?2:0;
    omit=0;
    manual=(data.paper||data.greedy).slice();
    draw();
  }
  function draw(){
    const d=db.colors[f],{edges}=d,xy=layouts[f],n=xy.length;
    const layers=m===3,own=m===4,play=m<2,remove=m===2,trial=m===5;
    const k=f<2||remove||trial?3:4;
    const colors=trial?d.trials[v]:layers?d.layer:own?manual:remove?d.without[omit]:(m?d.greedy:d.paper).map((x,i)=>i<step?x:0);
    const selected=trial?d.twins[v]:play?step-1:v;
    const vals=Array.from({length:k},(_,i)=>layers?i:i+1);
    const nb=x=>edges.flatMap(([a,b])=>a===x?[b]:b===x?[a]:[]);
    const shown=xy.map((_,i)=>i).filter(i=>!layers||i>=2);
    const nbr=nb(selected).filter(x=>colors[x]&&(!play||x<selected));
    const free=vals.filter(i=>!nbr.some(x=>colors[x]===i));
    const bad=edges.filter(([x,y],i)=>!layers&&(!remove||omit!==i)&&colors[x]&&colors[x]===colors[y]);
    const path=[v];
    if(layers)while(path.at(-1)!==10){
      const x=path.at(-1),y=nb(x).find(y=>y>=2&&colors[y]+1===colors[x]);
      if(y==null)break;
      path.push(y);
    }
    const text=[],note=[];
    let controls="";
    if(play){
      controls='<button data-place="0"'+(!step?' disabled':'')+'>从头开始</button>'+
        '<button data-place="'+(step-1)+'"'+(!step?' disabled':'')+'>上一步</button>'+
        '<b>'+step+' / '+n+'</b><button data-place="'+(step+1)+'"'+(step===n?' disabled':'')+'>下一步</button>'+
        '<button data-place="'+n+'"'+(step===n?' disabled':'')+'>全部染色</button>';
      if(step){
        text.push(label(selected)+"　→　"+colors[selected]);
        text.push("已染色的邻点　"+(nbr.map(label).join("、")||"无"));
        text.push("可用颜色　"+free.join("、"));
      }else text.push("已染顶点　0 / "+n);
      note.push("点选顶点，可跳到给该点染色的一步。");
    }else if(remove){
      controls=b("omit",(omit+edges.length-1)%edges.length,"上一条")+
        '<select id="colorCut" aria-label="删去的边">'+opts(edges.map(edgeName))+'</select>'+
        b("omit",(omit+1)%edges.length,"下一条");
      text.push("删去 "+edgeName(edges[omit]),"第 "+(omit+1)+" 条，共 "+edges.length+" 条");
      note.push("选择要删去的边，查看剩余图的一种 3 染色。虚线表示删去的边。");
    }else if(layers){
      text.push("z = "+label(10),"d(z, "+label(v)+") = "+colors[v],path.map(label).join(" → "));
      note.push("点选顶点，查看一条到 z 的最短路。");
    }else if(trial){
      controls=b("turn",(v+4)%5,"前一种")+'<b>'+(v+1)+' / 5</b>'+b("turn",(v+1)%5,"后一种");
      text.push("与中心同色的顶点　"+label(d.corners[v]),"未染色的顶点　"+label(selected),"三种颜色都已被邻点使用。");
      note.push("点选五边形上的顶点，让它与中心同色。粗线连接未染色的顶点和它的三个邻点。");
    }else{
      controls=vals.map(i=>b("ink",i,i,colors[v]===i)).join("")+b("ink",0,"擦除")+b("clear",0,"清空")+b("clear",1,"恢复");
      text.push("选中顶点　"+label(v),"已染顶点　"+colors.filter(Boolean).length+" / "+n);
      note.push("选取顶点和颜色，检查是否有同色的相邻点。");
    }
    if(!layers&&!play&&!trial)text.push(bad.length?"同色边　"+bad.map(edgeName).join("、"):"没有同色相邻点。");
    const lines=edges.map(([a,b],i)=>{
      const hot=trial?(a===selected||b===selected):layers&&path.some((w,j)=>j>0&&((w===b&&path[j-1]===a)||(w===a&&path[j-1]===b)));
      const state=remove&&i===omit?"omit":layers&&(a<2||b<2)?"pale":bad.includes(edges[i])?"clash":hot?"route":
        play&&a<step&&b<step&&(a===selected||b===selected)?"used":"";
      const geom='x1="'+xy[a][0]+'" y1="'+xy[a][1]+'" x2="'+xy[b][0]+'" y2="'+xy[b][1]+'"';
      return '<line '+geom+' class="'+state+'"/>'+(remove?'<line '+geom+' class="hit" data-omit="'+i+'"/>':"");
    }).join("");
    const nodes=xy.map(([x,y],i)=>{
      const faded=layers&&i<2,picked=remove?edges[omit].includes(i):i===selected;
      const key=remove||faded||(trial&&!d.corners.includes(i))?"":' role="button" tabindex="0" data-dot="'+i+'" aria-label="'+label(i)+'"';
      const tone=layers||!colors[i]?"":' t'+colors[i];
      return '<g transform="translate('+x+' '+y+')"'+key+' class="'+(faded?"pale":picked?"picked":"")+tone+'">'+
        '<title>'+label(i)+'</title><circle r="17"/><text>'+label(i)+'</text></g>';
    }).join("");
    $("colorDrawing").innerHTML='<svg viewBox="0 0 324 310" role="group" aria-label="'+examples[f]+'">'+lines+nodes+'</svg>';
    $("colorClasses").innerHTML=vals.map(i=>{
      const group=shown.filter(j=>colors[j]===i);
      return '<div><strong class="t'+(layers?0:i)+'">'+i+'</strong><span>'+(group.map(label).join("，")||"∅")+'</span></div>';
    }).join("");
    $("colorActions").innerHTML=controls;
    if(remove){
      const el=$("colorCut");
      el.value=omit;
      el.onchange=()=>{omit=+el.value;draw();$("colorCut").focus({preventScroll:true});};
    }
    $("colorSummary").classList.toggle("conflict",bad.length>0);
    $("colorSummary").innerHTML=text.map(t=>"<div>"+t+"</div>").join("");
    $("colorNote").textContent=note.join("");
  }
  sel.onchange=()=>{f=+sel.value;m=db.colors[f].paper?0:1;reset();};
  mode.onchange=()=>{const old=m;m=+mode.value;if(m<2&&old<2)draw();else reset();};
  panel.onclick=e=>{
    const el=e.target.closest("[data-dot],[data-omit],button");
    if(!el)return;
    const key=Object.keys(el.dataset)[0],i=+el.dataset[key];
    if(key==="dot"){if(m<2)step=i+1;else v=m===5?db.colors[f].corners.indexOf(i):i;}
    if(key==="turn")v=i;
    if(key==="place")step=i;
    if(key==="omit")omit=i;
    if(key==="ink")manual[v]=i;
    if(key==="clear")manual=i?(db.colors[f].paper||db.colors[f].greedy).slice():manual.fill(0);
    draw();
    if(e.detail===0){
      const next=key==="place"||key==="omit"||key==="turn"?[...panel.querySelectorAll("button")].find(q=>q.textContent===el.textContent):
        panel.querySelector('[data-'+key+'="'+i+'"]');
      next?.focus({preventScroll:true});
    }
  };
  panel.onkeydown=e=>{
    if(e.target.hasAttribute("data-dot")&&(e.key==="Enter"||e.key===" ")){
      e.preventDefault();e.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  };
  reset();
}

const salesViews = {"ex-5.5":0,"text-5.5-figure522":0,"text-5.5-printed":1,
  "text-5.5-prim":2,"text-5.5-pairs":3,"text-5.5-euler":4,"text-5.5-expanded":6,
  "text-5.5-lower":10,"text-5.5-bound":10,"text-5.5-choice":5,"text-5.5-swap":9,
  "def-5.5-p248-3":2,"thm-5.5.2":5,"eq-5.5.1":4,"eq-5.5.2":2,"eq-5.5.3":3,
  "problem-5.5.1":6,"problem-5.5.2":5,"problem-5.5.3":8,"problem-5.5.4":2};
function salesPanel(){
  return '<figure class="viz" id="salesPanel"><div class="vizBar"><select id="salesExample" aria-label="选择图">'+
    '<option value="0">例 5.5 · 图 5.22</option><option value="1">习题 5.5.1</option>'+
    '<option value="2">习题 5.5.2 与 5.5.3</option></select><select id="salesStage" aria-label="选择步骤"></select></div>'+
    '<div id="salesWork"><div id="salesDrawing"></div><div id="salesMatrix"></div></div>'+
    '<div class="vizBar" id="salesActions"></div><div id="salesReport" aria-live="polite"></div>'+
    '<div id="salesPath" class="vizBar"></div><figcaption id="salesNote"></figcaption></figure>';
}
function initSales(id){
  const sel=$("salesExample"),stage=$("salesStage"),panel=$("salesPanel");
  const cases=db.matching.sales,vs=[0,1,2,3,4,5],X=i=>"x"+"₁₂₃₄₅₆"[i];
  const xy=[[48,178],[171,228],[294,178],[294,72],[171,22],[48,72]];
  const tag=([a,b])=>6*Math.min(a,b)+Math.max(a,b);
  const eq=(e,f)=>tag(e)===tag(f),has=(list,e)=>list.some(f=>eq(e,f)),sum=a=>a.reduce((x,y)=>x+y,0);
  const legs=q=>q.slice(1).map((v,i)=>[q[i],v]),label=e=>e.map(X).join("−");
  const names=["原图的最优圈","两点间的最短路","最小树","奇度点的完备匹配","Euler 回","略去重复顶点","还原为货郎链","全部最优顺序","交换两条边","自行试换","最优圈的权的下界"];
  let f=["problem-5.5.1","text-5.5-swap"].includes(id)?1:
    ["problem-5.5.2","problem-5.5.3","text-5.5-choice"].includes(id)?2:0;
  let mode=salesViews[id],pair=[1,3],leg=-1,choice=0,printed=false,at=0,opt=0,cuts=[],test=[];
  function reset(){
    sel.value=f;
    const valid=i=>!(i===10&&f!==0||i===8&&f!==2||[0,6].includes(i)&&f===2);
    if(!valid(mode))mode=f===2?5:0;
    stage.innerHTML=names.map((s,i)=>valid(i)?'<option value="'+i+'">'+s+'</option>':"").join("");
    stage.value=mode;
    pair=f===2?[0,3]:[1,3];leg=-1;choice=0;printed=false;at=0;opt=0;cuts=[];
    test=(cases[f].moves[0]||cases[f].euler[0][1]).path.slice();
    draw();
  }
  function draw(){
    const data=cases[f],{edges,d,T,M,opts,direct,moves}=data;
    const [walk,cycle]=data.euler[choice],odd=M.flat(),labels=[],hints=[];
    const metric=([a,b])=>d[a][b],source=e=>edges.find(([z])=>eq(z,e))?.[1];
    const cost=(p,weight=metric)=>sum(legs(p).map(weight));
    const btn=(k,v,t,on,off)=>'<button data-'+k+'="'+v+'"'+(on==null?"":' aria-pressed="'+on+'"')+(off?" disabled":"")+'>'+t+'</button>';
    const path=(i,j)=>{
      const list=[i];
      while(i!==j){
        const a=source([i,j])===d[i][j]?j:vs.find(k=>source([i,k])+d[k][j]===d[i][j]);
        if(a===undefined||list.includes(a))throw new Error("Invalid shortest path data");
        list.push(a);i=a;
      }
      return list;
    };
    let q=[],controls="",newEdges=[],oldEdges=[],candidates=[],bold=[],muted=[],directWeights=false;
    const optimum=opts[0].weight,tree=sum(T.map(metric)),match=sum(M.map(metric));
    if(mode===0){
      q=direct;directWeights=true;
      labels.push("原图的最优圈　权 "+cost(q,source)+"　·　最优链　权 "+optimum);
      hints.push("加粗的边构成原图中唯一的 Hamilton 圈，反向走仍算同一个圈。");
    }else if(mode===1){
      q=path(...pair);directWeights=true;
      labels.push("最短路　"+q.map(X).join(" → ")+"　距离 "+metric(pair));
      if(f===0){
        controls=btn("print",0,"按原图计算",!printed)+btn("print",1,"印刷矩阵",printed);
        hints.push("图 5.22(b) 将第 2 行第 4 列印成 4。原图中 x₂ 与 x₄ 之间有权为 3 的边，两个方向的距离都是 3。");
      }else if(source(pair)>metric(pair)) hints.push("直接相连的边权为 "+source(pair)+"，经其他顶点的路更短。");
    }else if(mode===2||mode===3){
      bold=T;newEdges=mode===3?M:[];
      labels.push("最小树　"+T.map(metric).join(" + ")+" = "+tree);
      labels.push(mode===2?"奇度点　"+odd.slice().sort().map(X).join("、"):
        "完备匹配　"+M.map(label).join("、")+"　权 "+match);
      hints.push(mode===2?"按 Prim 算法选边的顺序列出边权。双圈标出奇度点。":
        "虚线表示匹配边。若它也是树边，则作为重边保留两条。");
    }else if(mode===4||mode===5||mode===6){
      q=mode===4?walk:mode===5?cycle.path:data.route;
      directWeights=mode===6;
      if(f===2)controls=data.euler.map((_,i)=>btn("choice",i,"第"+"一二"[i]+"条 Euler 回",i===choice)).join("");
      labels.push("Euler 回　"+tree+" + "+match+" = "+(tree+match)+"　·　略去重复顶点后　"+cycle.weight);
      if(mode===6)labels.push("原图的货郎链　权 "+cost(q,source)+"　·　最优链　权 "+optimum);
      if(mode===4)hints.push("端点相同的两条重边分开画出，分别计权。");
      if(mode===5)hints.push("按第一次经过的顺序保留顶点，最后回到起点。"+(f===2?"两条 Euler 回略去重复顶点后，所得圈的权不同。":""));
      if(mode===6)hints.push(f===0?"将 x₃−x₄ 换成 x₃−x₂−x₄。":"将 x₃−x₅ 和 x₄−x₆ 分别换成 x₃−x₂−x₅ 和 x₄−x₁−x₆。");
    }else if(mode===7){
      q=opts[opt].path;
      controls=btn("opt",(opt+opts.length-1)%opts.length,"上一个")+"<span>第 "+(opt+1)+" 个，共 "+opts.length+" 个</span>"+btn("opt",(opt+1)%opts.length,"下一个");
      labels.push("距离完全图的最优圈　权 "+optimum);
      hints.push("固定起点 x₁，枚举其余五个顶点的 120 种顺序。这里将两个方向分别列出。");
    }else if(mode===8){
      q=moves[at].path;
      controls=moves.map((s,i)=>btn("at",i,(i===0?"起始　":"")+s.weight,i===at)).join(" → ");
      labels.push("当前圈的权　"+moves[at].weight+"　·　最优值　"+optimum);
      if(at+1<moves.length){
        const follow=legs(moves[at+1].path);
        oldEdges=legs(q).filter(e=>!has(follow,e));newEdges=follow.filter(e=>!has(legs(q),e));
        hints.push("下一步删去 "+oldEdges.map(label).join("、")+"，加入虚线所示的 "+newEdges.map(label).join("、")+"。");
      }else hints.push("没有能使总权严格减少的两边交换。此处已达到最优值。");
    }else if(mode===10){
      bold=T.filter(e=>!e.includes(2));
      newEdges=vs.filter(i=>i!==2).map(i=>[2,i]).sort((a,b)=>metric(a)-metric(b)).slice(0,2);
      const small=sum(bold.map(metric)),add=newEdges.map(metric);
      labels.push("删去 x₃ 后的最小树　权 "+small+"　·　最优值　"+optimum);
      labels.push("下界　"+small+" + "+add.join(" + ")+" = "+(small+sum(add)));
      hints.push("实线表示删去 x₃ 后的最小树。虚线表示与 x₃ 关联的两条权最小的边。");
    }else{
      q=test;
      const swapped=(i,j)=>[...q.slice(0,i+1),...q.slice(i+1,j+1).reverse(),...q.slice(j+1)];
      for(let i=0;i<6;i++)for(let j=i+2;j<6;j++)if(j-i!==5&&cost(swapped(i,j))<cost(q))candidates.push([i,j]);
      labels.push("当前圈的权　"+cost(q)+"　·　最优值　"+optimum);
      let delta=0;
      if(cuts.length===2){
        const after=swapped(...cuts);
        delta=cost(q)-cost(after);oldEdges=cuts.map(i=>legs(q)[i]);newEdges=legs(after).filter(e=>!has(legs(q),e));
        labels.push(newEdges.length?"换边后　"+cost(after)+(delta>0?"　减少 "+delta:"　没有改善"):"两条边有公共端点。");
      }else if(cuts.length)oldEdges=[legs(q)[cuts[0]]];
      controls=btn("apply",0,"换边",null,delta<=0)+btn("hint",0,"提示",null,!candidates.length)+btn("reset",0,"重置");
      hints.push(candidates.length?"在下方选两条边。总权严格减少时才可换边。":cost(q)>optimum?
        "任意一次两边交换都不能减少总权，但还有更短的圈。":"已达到最优值。");
    }
    if(q.length){
      bold=legs(q);
      if(mode!==9&&leg>=0){
        const e=bold[leg];
        labels.push("第 "+(leg+1)+" 步　"+e.map(X).join(" → ")+"　权 "+(directWeights?source(e):metric(e))+"　累计 "+cost(q.slice(0,leg+2),directWeights?source:metric));
      }
    }
    if(directWeights)muted=edges.map(e=>e[0]).filter(e=>!has(bold,e));
    const focus=mode===1?[pair]:mode!==9&&leg>=0?[bold[leg]]:[];
    const color=e=>has(focus,e)?"picked":has(oldEdges,e)?"lost":has(bold,e)?"used":has(newEdges,e)?"added":"";
    const group=bold.concat(newEdges),seen=new Set(),strokes=muted.concat(group),printedAt=[];
    let diagram="",nodes="",weights="";
    function line([a,b],kind,rail=0,caption=false){
      let [x,y]=xy[a],[u,v]=xy[b],dx=u-x,dy=v-y,D=Math.hypot(dx,dy);
      const ox=-dy/D,oy=dx/D,c=(x+u)/2+rail*ox,h=(y+v)/2+rail*oy;
      diagram+='<path class="'+kind+'" d="M'+x+' '+y+' Q'+c+' '+h+' '+u+' '+v+'"/>';
      if(caption){
        let best=-Infinity,tx,ty;
        for(const t of [.5,.41,.59,.33,.67,.26,.74,.2,.8]){
          const L=(1-t)*(1-t),R=2*t*(1-t),px=x*L+c*R+u*t*t,py=y*L+h*R+v*t*t;
          const dist=([s,r])=>Math.hypot(px-s,py-r);
          let gap=Math.min(18,...xy.map(pt=>dist(pt)-16),...printedAt.map(pt=>dist(pt)-12));
          for(const e of strokes){
            if(eq(e,[a,b]))continue;
            const [i,j]=xy[e[0]],[g,k]=xy[e[1]],sx=g-i,sy=k-j;
            const t0=Math.max(0,Math.min(1,((px-i)*sx+(py-j)*sy)/(sx*sx+sy*sy)));
            gap=Math.min(gap,dist([i+t0*sx,j+t0*sy]));
          }
          if(gap>best){best=gap;tx=px;ty=py}
        }
        printedAt.push([tx,ty]);
        weights+='<text class="salesCost '+kind+'" x="'+tx+'" y="'+ty+'">'+
            (directWeights?source([a,b]):d[a][b])+'</text>';
      }
    }
    muted.forEach(e=>line(e,"faint",0,mode===0));
    group.forEach((e,i)=>{
      const twice=group.filter(t=>eq(e,t)).length>1;
      const turn=twice?(e[0]<e[1]?1:-1)*(seen.has(tag(e))?29:-29):0;
      const now=i>=bold.length?"added":has(oldEdges,e)?"lost":
        (mode!==9&&leg===i||mode===1)?"picked":"used";
      line(e,now,turn,!twice||mode!==4||leg<0||leg===i);
      seen.add(tag(e));
    });
    vs.forEach(i=>{
      const ring=[2,3].includes(mode)&&odd.includes(i),here=focus.length&&focus[0].includes(i);
      nodes+='<g transform="translate('+xy[i].join(",")+')" class="'+(here?"picked":"")+'">'+
        (ring?'<circle r="21" class="ring"/>':"")+'<circle r="16"/><text>'+X(i)+'</text></g>';
    });
    $("salesDrawing").innerHTML='<svg viewBox="0 -3 342 256" role="img" aria-label="'+names[mode]+'">'+diagram+weights+nodes+'</svg>';
    const board=vs.map(i=>'<tr><th scope="row">'+X(i)+'</th>'+vs.map(j=>{
      const err=printed&&mode===1&&f===0&&i===1&&j===3;
      const kind=err?"lost":color([i,j]),v=err?4:mode===0?(i===j?0:source([i,j])??"–"):d[i][j];
      return '<td><button data-matrix="'+(i*6+j)+'" class="'+kind+'" aria-label="'+X(i)+" 到 "+X(j)+"　"+v+'">'+v+'</button></td>';
    }).join("")+'</tr>').join("");
    $("salesMatrix").innerHTML='<table><caption>'+(mode===0?"原图的边权":mode===1&&printed?"图 5.22(b) 印刷矩阵":"最短路距离")+'</caption><thead><tr><td></td>'+
      vs.map(i=>'<th scope="col">'+X(i)+'</th>').join("")+'</tr></thead><tbody>'+board+'</tbody></table>';
    $("salesActions").innerHTML=controls;
    $("salesReport").innerHTML=labels.map(t=>"<div>"+t+"</div>").join("");
    $("salesPath").innerHTML=mode===9?legs(q).map((e,i)=>btn("cut",i,label(e),cuts.includes(i))).join(""):
      q.length>1?btn("leg",-1,"全程",leg===-1)+legs(q).map(([i,j],k)=>btn("leg",k,X(i)+"→"+X(j),leg===k)).join(""):"";
    if(mode===1||mode===0)hints.push("点选矩阵中的数值，可查看相应的最短路。");
    if(f===1)hints.push("习题图未标注顶点，从左下角起沿图的外沿逆时针依次编号。");
    $("salesNote").textContent=hints.join("");
  }
  sel.onchange=()=>{f=+sel.value;reset()};
  stage.onchange=()=>{mode=+stage.value;leg=-1;cuts=[];draw()};
  panel.addEventListener("click",event=>{
    const button=event.target.closest("button");
    if(!button)return;
    const key=Object.keys(button.dataset)[0],v=+button.dataset[key];
    if(key==="matrix"){pair=[Math.floor(v/6),v%6];mode=1;stage.value=mode;leg=-1;}
    if(key==="leg")leg=v;
    if(key==="print")printed=!!v;
    if(key==="choice"){choice=v;leg=-1;}
    if(key==="at"){at=v;leg=-1;}
    if(key==="opt"){opt=v;leg=-1;}
    if(key==="cut")cuts=cuts.includes(v)?cuts.filter(i=>i!==v):[...cuts.slice(-1),v].sort((a,b)=>a-b);
    if(key==="apply"){test.splice(cuts[0]+1,cuts[1]-cuts[0],...test.slice(cuts[0]+1,cuts[1]+1).reverse());cuts=[];}
    if(key==="reset"){test=(cases[f].moves[0]||cases[f].euler[choice][1]).path.slice();cuts=[];}
    if(key==="hint"){
      const d=cases[f].d,weight=a=>sum(legs(a).map(([i,j])=>d[i][j]));
      for(let i=0;i<6;i++)for(let j=i+2;j<6;j++){
        const trial=[...test.slice(0,i+1),...test.slice(i+1,j+1).reverse(),...test.slice(j+1)];
        if(weight(trial)<weight(test))cuts=[i,j];
      }
    }
    draw();
    if(event.detail===0)panel.querySelector('[data-'+key+'="'+v+'"]')?.focus({preventScroll:true});
  });
  reset();
}

function assignmentPanel(){
  return '<figure class="viz" id="assignPanel"><div class="vizBar"><select aria-label="矩阵" id="assignCase">'+
    ["图 5.16 与图 5.17","习题 5.4.3 的矩阵 W","习题 5.4.3 的矩阵 W′","习题 5.4.4","习题 5.4.5 的矩阵 A","习题 5.4.5 的矩阵 B"]
      .map((t,i)=>'<option value="'+i+'">'+t+'</option>').join("")+
    '</select><span class="vizBar" id="assignGoal"></span></div><div id="assignTabs" class="vizBar"></div>'+
    '<div id="assignWork"><div id="assignBoard"></div><div id="assignGraph"></div></div>'+
    '<div id="assignTools" class="vizBar"></div><div id="assignInfo" aria-live="polite"></div>'+
    '<figcaption id="assignCaption"></figcaption></figure>';
}
function initAssignment(id){
  const {cases,book}=db.matching.assignment,sel=$("assignCase"),tools=$("assignTools"),panel=$("assignPanel");
  const idx=[0,1,2,3,4],xy=["x","y"].map(s=>i=>s+"₁₂₃₄₅"[i]),[X,Y]=xy;
  let fig=({"problem-5.4.3":1,"problem-5.4.4":3,"problem-5.4.5":5,"text-5.4-support":5,"def-5.4-p245-1":4})[id]||0;
  let goal=["ex-5.4.3","def-5.4-p240-1","eq-5.4.3","eq-5.4.4","thm-5.4.2"].includes(id)?1:0;
  let view=fig===5&&id==="problem-5.4.5"||id==="def-5.4-p245-1"?2:
    fig>0||["text-5.4-cases","text-5.4-several","text-5.4-orders","text-5.4-range"].includes(id)?1:0;
  let turn=["ex-5.4.2","text-5.4-update","problem-5.4.1"].includes(id)?cases[0].maximum.findIndex(t=>t.alpha>0):0;
  let opt=0,custom=idx.slice();
  sel.value=fig;
  const fmt=p=>"("+p.map(k=>k+1).join(", ")+")";
  const match=(m,i,j)=>m.some(([x,y])=>x===i&&y===j);
  const btn=(k,v,t,on)=>'<button data-'+k+'="'+v+'"'+(on===undefined?"":' aria-pressed="'+on+'"')+'>'+t+'</button>';
  function choices(){
    const c=cases[fig],paths=c[goal?"low":"high"],preferred=fig===0?book.slice(goal?2:0,goal?3:2):[];
    return [...paths].sort((a,b)=>{
      const rank=x=>preferred.findIndex(p=>fmt(p)===fmt(x));
      return (rank(a)<0?5:rank(a))-(rank(b)<0?5:rank(b))||fmt(a).localeCompare(fmt(b));
    });
  }
  function draw(){
    const c=cases[fig],tr=c[goal?"minimum":"maximum"],opts=choices(),cur=tr[turn];
    const p=view===2?custom:opts[opt],show=view===0,finished=turn===tr.length-1;
    const M=show?cur.M:p.map((j,i)=>[i,j]),path=show?cur.path:[];
    const val=(i,j)=>show&&goal?c.peak-c.board[i][j]:c.board[i][j];
    const tight=(i,j)=>show&&val(i,j)===cur.x[i]+cur.y[j];
    const at=(i,j)=>match(M,i,j),on=(i,j)=>match(path,i,j);
    $("assignGoal").innerHTML=view===2?"":["最大权","最小权"].map((t,i)=>btn("goal",i,t,goal===i)).join("");
    $("assignTabs").innerHTML=["逐步计算","全部最优解","自选对角线"].map((t,i)=>btn("view",i,t,i===view)).join("");
    const tableHead=(a,b)=>'<th scope="'+b+'">'+a+'</th>';
    const cell=(i,j)=>{
      const cls=[tight(i,j)?"tight":"",at(i,j)?"chosen":"",on(i,j)?"changing":""].join(" ");
      const number=view===2?'<button data-swap="'+(5*i+j)+'" aria-label="'+X(i)+' '+Y(j)+'　'+val(i,j)+
        '" aria-pressed="'+at(i,j)+'">'+val(i,j)+'</button>':val(i,j);
      return '<td class="'+cls+'">'+number+"</td>";
    };
    const matrix='<table aria-label="'+(goal&&show?"变换后的矩阵":"原矩阵")+'"><thead><tr><th>'+
      (goal&&show?"W*":"W")+'</th>'+idx.map(j=>tableHead(Y(j),"col")).join("")+
      (show?'<th scope="col" aria-label="行标号">ℓ</th>':"")+'</tr></thead><tbody>'+
      idx.map(i=>"<tr>"+tableHead(X(i),"row")+idx.map(j=>cell(i,j)).join("")+
        (show?'<td class="dual">'+cur.x[i]+'</td>':"")+"</tr>").join("")+
      (show?'<tr><th scope="row" aria-label="列标号">ℓ</th>'+cur.y.map(v=>'<td class="dual">'+v+'</td>').join("")+"<td></td></tr>":"")+
      "</tbody></table>";
    $("assignBoard").innerHTML=matrix;
    const pos=(i,t)=>[28+75*i,26+156*t],line=(i,j,cls)=>'<line class="'+cls+'" x1="'+pos(i,0)[0]+'" x2="'+pos(j,1)[0]+'" y1="26" y2="182"/>';
    const base=idx.flatMap(i=>idx.filter(j=>tight(i,j)).map(j=>line(i,j,"edge"))).join("");
    const lines=M.map(([i,j])=>line(i,j,on(i,j)?"old":"in")).join("")+
      path.map(([i,j])=>at(i,j)?"":line(i,j,"new")).join("");
    const vertices=xy.flatMap((f,t)=>idx.map(i=>'<g transform="translate('+pos(i,t)+')" class="'+
      (show&&(t?cur.T:cur.S).includes(i)?"here":"")+'"><circle r="18"/><text>'+f(i)+'</text></g>')).join("");
    $("assignGraph").innerHTML='<svg viewBox="0 0 356 208" role="img" aria-label="'+(show?"等子图":"匹配")+'">'+base+lines+vertices+'</svg>';
    const score=M.reduce((a,[i,j])=>a+c.board[i][j],0),rows=[],hints=[];
    if(show){
      tools.innerHTML=btn("go","reset","重新开始")+btn("go","prev","上一步")+
        '<span>第 '+(turn+1)+' 步，共 '+tr.length+' 步</span>'+btn("go","next",finished?"下一步":cur.alpha?"调整标号":"沿路换边");
      tools.querySelector('[data-go="prev"]').disabled=turn===0;
      tools.querySelector('[data-go="next"]').disabled=finished;
      const total=cur.x.concat(cur.y).reduce((s,v)=>s+v,0);
      rows.push((goal?"W* = "+c.peak+"J − W　　 ":"")+"标号之和　"+total);
      if(cur.alpha){
        rows.push("S = {"+cur.S.map(X).join(", ")+"}　 T = {"+cur.T.map(Y).join(", ")+"}　 α = "+cur.alpha);
      }else if(!finished){
        rows.push("增广路　"+X(path[0][0])+" — "+path.map(([i,j],k)=>k%2?X(i):Y(j)).join(" — "));
        hints.push("虚线表示增广路中即将加入的边。");
      }else{
        const sol=idx.map(i=>M.find(([x])=>x===i)[1]);
        rows.push("所选列　"+fmt(sol),(goal?"按原矩阵计算　5 × "+c.peak+" − "+total+" = ":"最大权　")+score);
        hints.push("当前匹配共有 5 条边，权等于标号之和。");
      }
      hints.unshift("边框标出等子图中的边，底色标出当前匹配。");
    }else{
      rows.push("所选列　"+fmt(p)+"　 对角线的权　"+score);
      if(view===1){
        tools.innerHTML=opts.map((q,i)=>btn("option",i,i+1,i===opt)).join("");
        const result=idx.map(i=>tr.at(-1).M.find(([x])=>x===i)[1]);
        const marks=[];
        if(!fig&&book.some(q=>fmt(p)===fmt(q)))marks.push("教材方案");
        if(fmt(result)===fmt(p))marks.push("程序所得方案");
        if(marks.length)rows.push(marks.join("　"));
        hints.push("最优方案共 "+opts.length+" 个。");
      }else{
        tools.innerHTML=btn("custom","main","主对角线")+btn("custom","swap","交换前两行所选列");
        hints.push("选取任一格，将这一行与占用该列的行交换所选的列。");
      }
      if(fig===5)rows.push(p.every((j,i)=>c.board[i][j]!==0)?"所选元素均非零":"所选元素中有零");
    }
    $("assignInfo").innerHTML=rows.map(r=>"<div>"+r+"</div>").join("");
    $("assignCaption").textContent=hints.join("");
  }
  sel.onchange=()=>{fig=+sel.value;turn=opt=0;custom=idx.slice();draw();};
  panel.onclick=e=>{
    const b=e.target.closest("button");if(!b)return;
    const [key,value]=Object.entries(b.dataset)[0];
    const restore=document.activeElement===b;
    if(key==="goal"){goal=+value;turn=opt=0;}
    else if(key==="view"){view=+value;}
    else if(key==="go")turn=value==="reset"?0:turn+(value==="next"?1:-1);
    else if(key==="option")opt=+value;
    else if(key==="custom")custom=value==="swap"?[1,0,2,3,4]:idx.slice();
    else if(key==="swap"){
      const a=Math.floor(+value/5),z=custom.indexOf(+value%5);
      [custom[a],custom[z]]=[custom[z],custom[a]];
    }
    draw();
    if(restore)panel.querySelector('[data-'+key+'="'+value+'"]')?.focus({preventScroll:true});
  };
  draw();
}
const matchViews={
  "def-5.3-p234-1":18,"text-5.3-maintain":18,"text-5.3-stop":18,"ex-5.3.1":18,
  "ex-5.3.2":19,"def-5.3-p231-3":19,"text-5.3-model":19,"thm-5.3.2":18,
  "text-5.3-time":20,"problem-5.3.4":21,"problem-5.3.5":20,"text-5.3-many":21,"text-5.3-compare":21,
  "def-5.3-p231-1":16,"def-5.3-p231-2":16,"lem-5.3":16,"thm-5.3.1":16,
  "text-5.3-figure513":16,"text-5.3-toggle":16,"text-5.3-parts":16,"problem-5.3.2":16,
  "def-5.3-p237-1":17,"def-5.3-p237-2":17,"problem-5.3.6":17,"text-5.3-five":17,"text-5.3-regular":17,
  "problem-5.2.8":14,"problem-5.2.11":15,"def-5.2-p230-1":15,"def-5.2-p230-2":15,
  "conj-5.2-vizing":15,"text-5.2-packing":15,"text-5.2-domination":15,"text-5.2-square":15,
  "def-5.2-p226-1":11,"def-5.2-p226-2":11,"def-5.2-p226-3":11,"def-5.2-p226-4":11,
  "text-5.2-figure59":11,"thm-5.2.1":11,"cor-5.2.1.1":11,"cor-5.2.1.2":11,
  "text-5.2-figure510":12,"thm-5.2.2":12,"def-5.2-p227-1":12,"def-5.2-p227-2":12,
  "def-5.2-p227-3":12,"text-5.2-figure512":13,"thm-5.2.5":13,"text-5.2-after":13,
  "text-5.1-barrier":10,"text-5.1-critical":10,"text-5.1-attach":10,"text-5.1-figure54":10,
  "text-5.1-three":10,"text-5.1-edgecut":2,"text-5.1-viahall":2,"problem-5.1.12":2,
  "text-5.1-figure51":0,"text-5.1-max":0,"def-5.1-p213-1":0,"def-5.1-p213-2":0,
  "def-5.1-p213-3":0,"def-5.1-p213-4":0,"def-5.1-p213-5":1,"def-5.1-p213-6":0,
  "text-5.1-network":2,"thm-5.1.1":2,"thm-5.1.3":2,"eq-5.1.1":3,"text-5.1-figure53":3,
  "cor-5.1.1.1":1,"cor-5.1.1.3":3,"problem-5.1.8":3,"eq-5.1.4":0,
  "def-5.1-p216-1":4,"eq-5.1.2":4,"thm-5.1.2":4,"cor-5.1.2.1":4,"cor-5.1.2.2":4,
  "text-5.1-figure55":4,"text-5.1-figure56":5,"cor-5.1.2.3":5,"def-5.1-p225-2":5,
  "def-5.1-p225-3":5,"problem-5.1.11":9,"text-5.1-petersen":9,"text-5.1-factors":5,
  "text-5.1-figure57":6,"def-5.1-p220-1":6,"def-5.1-p220-2":6,"def-5.1-p220-3":7,
  "def-5.1-p220-4":7,"def-5.1-p220-5":8,"text-5.1-numbers":8,"text-5.1-minimal":6
};
function matchPanel(){
  return '<figure class="viz" id="matchPanel"><div class="vizBar">'+
    '<select id="matchFig" aria-label="图">'+["5.1(a)","5.1(b)","5.2","5.3","5.5","5.6","5.7(a)","5.7(b)","5.7(c)","Petersen 图","5.4 的例子","5.9","5.10 的例子","5.12 的例子","习题 5.2.8","C₄ □ C₄","图 5.13","补成拉丁方","图 5.14","图 5.15","习题 5.3.5(a)","习题 5.3.5(b)"].map((n,i)=>
      '<option value="'+i+'">'+(i===9||i>13?n:"图 "+n)+'</option>').join("")+
    '</select><span class="vizBar" id="matchModes"></span></div>'+
    '<div id="matchPlot"></div><div class="vizBar" id="matchTools"></div>'+
    '<div id="matchInfo" aria-live="polite"></div><figcaption id="matchCaption"></figcaption></figure>';
}
function initMatch(id){
  const select=$("matchFig"),plot=$("matchPlot"),info=$("matchInfo"),caption=$("matchCaption"),
    modes=$("matchModes"),tools=$("matchTools"),data=db.matching;
  const sub=n=>String(n).replace(/\d/g,i=>"₀₁₂₃₄₅₆₇₈₉"[i]),X=i=>"x"+sub(i+1),Y=i=>"y"+sub(i+1);
  const seq=n=>Array.from({length:n},(_,i)=>i),set=a=>a.length?"{"+a.join(", ")+"}":"∅";
  const button=(key,val,label,on)=>'<button data-'+key+'="'+val+'"'+
    (on===undefined?"":' aria-pressed="'+String(on)+'"')+'>'+label+'</button>';
  const action=(key,val,label,on)=>' data-'+key+'="'+val+'" role="button" tabindex="0" aria-label="'+label+
    '" aria-pressed="'+String(on)+'"';
  function svg(w,h,body){
    plot.innerHTML='<svg viewBox="0 0 '+w+' '+h+'" aria-label="'+select.selectedOptions[0].text+'">'+body+'</svg>';
  }
  function vertex([x,y],label,cls="",attrs="",r=19){
    return '<g class="mnode '+cls+'" transform="translate('+x+' '+y+')"'+attrs+'>'+
      '<circle r="'+r+'"/><text>'+label+'</text></g>';
  }
  function segment([a,b],[x,y],cls,arrow=false){
    const d=Math.hypot(a-x,b-y),t=arrow?22/d:0;
    return '<path class="medge '+cls+'" d="M'+a+','+b+' L'+(x+(a-x)*t)+','+(y+(b-y)*t)+'"'+
      (arrow?' marker-end="url(#matchTip)"':"")+'/>';
  }
  let fig=matchViews[id],mode=0,round=0,chosen=new Set(),pick=[1,1,1];
  function barrier(){
    const order=["123","132","213","231","312","321"],perm=order[round],g=data.barrier;
    const triangles=seq(3),sel=triangles.map(i=>3*i+pick[i]);
    const labels=seq(9).map(i=>X(i)).concat(triangles.map(i=>"s"+sub(i+1)));
    const point=seq(9).map(i=>[84+Math.floor(i/3)*156+[-47,0,47][i%3],i%3===1?132:50])
      .concat(triangles.map(i=>[84+156*i,258]));
    const line=([u,v],cls)=>segment(point[u],point[v],cls);
    const internal=g.flatMap((rows,i)=>rows.map((r,j)=>line(r[0],mode===3&&pick[i]===j?"picked":"hit")));
    const used=triangles.map(i=>g[i][pick[i]][Number(perm[i])]);
    let links="";
    if(mode===0)links=g.flatMap(t=>t.flatMap(row=>row.slice(1).map(e=>line(e,"")))).join("");
    if(mode>=2)links=used.map(e=>line(e,"picked")).join("");
    const stage=["原图","删去 U","分支配对","完备匹配"];
    const nodes=point.map((p,i)=>vertex(p,labels[i],mode===1&&i>=9?"erased":
      mode>=2&&(i>=9||sel.includes(i))?"selected":i>=9?"neighbor":"",
      i<9&&mode>=2?action("choose",i,labels[i],sel.includes(i)):"",21)).join("");
    svg(480,306,links+internal.join("")+nodes);
    modes.innerHTML=stage.map((n,j)=>button("mode",j,n,j===mode)).join("");
    tools.innerHTML=mode<2?"":"<span>配对次序</span>"+order.map((n,j)=>button("order",j,n,j===round)).join("")+
      button("op","start","恢复");
    const show=e=>e.map(v=>labels[v]).join("−");
    const rest=triangles.map(i=>g[i][pick[i]][0]);
    info.classList.remove("fail");
    info.innerHTML=mode<2?"<b>"+(mode?"o(G−U) = 3 = |U|":"ν = 12　ε = 36")+"</b><div>U = "+set(labels.slice(9))+"</div>":
      "<b>"+(mode===3?"|M| = 6":"|U| = 3")+"</b><div>"+set(used.map(show))+"</div>"+
      (mode===3?"<div>"+set(rest.map(show))+"</div>":"");
    caption.textContent=["U 中的三个顶点分别与三个三角形的所有顶点相邻。","删去 U 后剩下三个奇分支。每个分支都是三角形。",
      "点选三角形中的顶点，就能改选该三角形与 U 相配的顶点。为便于查看，配对时只画出三条用到的连接边。",
      "点选三角形中的顶点，就能改选该三角形与 U 相配的顶点。各三角形中未选的两点由一条边相连。"][mode];
  }
  function hall(){
    const d=data.hall[fig],network=fig===2,matching=mode===1,cover=mode===2;
    const left=seq(d.n),right=seq(d.m),S=left.filter(i=>chosen.has(i)),
      N=right.filter(j=>d.edges.some(([x,y])=>chosen.has(x)&&j===y)),A=left.filter(i=>!chosen.has(i));
    const xx=network?116:66,yy=network?344:394,h=network?340:298,
      xy=(x,i,n)=>[x,h/2+(i-(n-1)/2)*55],px=i=>xy(xx,i,d.n),py=i=>xy(yy,i,d.m);
    const matched=e=>d.matching.includes(e),sat=(i,t)=>d.matching.some(e=>d.edges[e][t]===i);
    let paths="",nodes="";
    if(network){
      const a=[28,h/2],z=[432,h/2];
      paths='<defs><marker id="matchTip" markerUnits="userSpaceOnUse" markerWidth="10" markerHeight="10" '+
        'refX="9" refY="5" orient="auto"><path d="M0 0L10 5L0 10Z" fill="context-stroke"/></marker></defs>'+
        left.map(i=>segment(a,px(i),matching&&sat(i,0)?"picked":"",true)).join("")+
        right.map(i=>segment(py(i),z,matching&&sat(i,1)?"picked":"",true)).join("");
      nodes=vertex(a,"x")+vertex(z,"y");
    }
    d.edges.map(([x,y],e)=>({x,y,on:matching?matched(e):cover?!chosen.has(x)||N.includes(y):chosen.has(x)}))
      .sort((a,b)=>a.on-b.on).forEach(({x,y,on})=>{
        paths+=segment(px(x),py(y),on?(matching?"picked":cover?"hit":"near"):"",network);
      });
    nodes+=left.map(i=>{
      const on=matching?sat(i,0):chosen.has(i)!==cover;
      return vertex(px(i),X(i),on?"selected":"",matching?"":action("x",i,X(i),chosen.has(i)));
    }).join("")+right.map(j=>vertex(py(j),Y(j),matching?(sat(j,1)?"selected":""):N.includes(j)?
      (cover?"selected":"neighbor"):"")).join("");
    svg(460,h,paths+nodes);
    modes.innerHTML=["邻集","最大匹配","点覆盖"].map((l,i)=>button("mode",i,l,i===mode)).join("");
    tools.innerHTML=matching?"":button("op","all","全部选中")+button("op","none","清空")+button("op","start","恢复");
    const count=d.matching.length;
    info.classList.toggle("fail",!matching&&!cover&&S.length>N.length);
    if(matching){
      const es=d.matching.map(e=>{const [i,j]=d.edges[e];return X(i)+(network?"→":"")+Y(j);});
      info.innerHTML='<b>α′(G) = '+count+(network?"　ζ(x,y) = "+count:"")+'</b><div>M = '+set(es)+'</div>';
      caption.textContent=count*2===d.n+d.m?"完备匹配":"";
    }else{
      const T=A.map(X).concat(N.map(Y));
      info.innerHTML=cover?'<b>|T| = '+T.length+'　β(G) = '+count+'</b><div>T = (X ∖ S) ∪ N(S) = '+set(T)+'</div>':
        '<b>|S| = '+S.length+'　|N(S)| = '+N.length+'　|S| − |N(S)| = '+(S.length-N.length)+
        '</b><div>S = '+set(S.map(X))+'　N(S) = '+set(N.map(Y))+'</div>';
      caption.textContent=(cover?"":"选择 X 中的顶点，查看它们在 Y 中的邻点。")+
        (cover?(network?"T₁ = "+set(A.map(X))+"　T₂ = "+set(N.map(Y))+"　":"")+
          (T.length===count?"最小点覆盖":"点覆盖"):S.length>N.length?"此处违反 Hall 条件。":
            count===d.n?"所有子集均满足 Hall 条件。":"该子集满足 Hall 条件，但另有子集不满足。");
    }
  }
  function cubic(){
    const edges=data.cubic,vs=seq(16),order=[],component=Array(16).fill(-1);
    for(const v of vs){
      if(chosen.has(v)||component[v]>=0)continue;
      const q=[v];
      component[v]=order.length;
      for(const x of q)for(const [a,b] of edges){
        const y=a===x?b:b===x?a:-1;
        if(y>=0&&!chosen.has(y)&&component[y]<0){component[y]=order.length;q.push(y);}
      }
      order.push(q.length);
    }
    const p=[[220,226]];
    for(const i of seq(3)){
      const angle=-Math.PI/2+i*2*Math.PI/3,c=Math.cos(angle),s=Math.sin(angle);
      for(const [d,t] of [[72,0],[186,-42],[186,42],[124,-42],[124,42]])
        p.push([220+c*d-s*t,226+s*d+c*t]);
    }
    const odd=order.filter(n=>n%2).length,removed=vs.filter(i=>chosen.has(i));
    const paths=edges.map(([a,b])=>segment(p[a],p[b],chosen.has(a)||chosen.has(b)?"gone":"hit")).join("");
    const nodes=vs.map(i=>vertex(p[i],i,chosen.has(i)?"erased":order[component[i]]%2?"neighbor":"selected",
      action("remove",i,i,chosen.has(i)),20)).join("");
    svg(440,392,paths+nodes);
    modes.innerHTML=button("op","none","恢复全部顶点")+button("op","start","S = {0}");
    tools.innerHTML='<span class="oddkey">奇分支</span><span class="evenkey">偶分支</span>';
    info.classList.toggle("fail",odd>removed.length);
    info.innerHTML='<b>o(G−S) = '+odd+(odd>removed.length?" &gt; ":" ≤ ")+'|S| = '+removed.length+
      '</b><div>S = '+set(removed)+'</div><div>分支的阶　'+(order.join("，")||"∅")+'</div>';
    caption.textContent="选择一个顶点，可将它删去或恢复。";
  }
  function factors(){
    const p=seq(5).map(i=>[200+157*Math.sin(2*Math.PI*i/5),183-157*Math.cos(2*Math.PI*i/5)]);
    p.push([200,183]);
    const line=([a,b,i])=>segment(p[a],p[b],i===round?"picked":round===5?"hit":"");
    const touch=([a,b,i])=>'<g'+action("round",i,X(a)+X(b),round===i)+'><title>'+
      X(a)+X(b)+' ∈ M'+sub(i+1)+'</title>'+segment(p[a],p[b],"wide")+'</g>';
    const edges=data.rounds;
    svg(400,350,edges.filter(e=>e[2]!==round).map(line).join("")+
      edges.filter(e=>e[2]===round).map(line).join("")+edges.map(touch).join("")+
      p.map((xy,i)=>vertex(xy,X(i),i===round||i===5?"selected":"",
        i===5?"":action("round",i,X(i),round===i))).join(""));
    modes.innerHTML=button("round",5,"全部匹配",round===5);
    tools.innerHTML=seq(5).map(i=>button("round",i,"M"+sub(i+1),round===i)).join("");
    info.classList.remove("fail");
    info.innerHTML=seq(5).filter(i=>i===round||round===5).map(i=>'<div>M'+sub(i+1)+' = '+
      set(edges.filter(e=>e[2]===i).map(([a,b])=>X(a)+X(b)))+'</div>').join("");
    caption.textContent="点选一条边，查看它所在的完备匹配。";
  }
  function covers(){
    const cycle=fig===8,edges=cycle?seq(5).map(i=>[i,(i+1)%5]):data.cover.edges;
    const pos=cycle?seq(5).map(i=>[180+142*Math.sin(i*2*Math.PI/5),170-142*Math.cos(i*2*Math.PI/5)]):
      [[170,30],[70,102],[270,102],[44,182],[170,182],[296,182],[70,268],[270,268]];
    const M=cycle?[0,2]:data.cover.matching,matching=mode===1;
    const uncovered=edges.filter(([x,y])=>!chosen.has(x)&&!chosen.has(y));
    const selected=seq(pos.length).filter(v=>chosen.has(v)),minimal=selected.every(v=>
      edges.some(([x,y])=>(x===v&&!chosen.has(y))||(y===v&&!chosen.has(x))));
    const paths=edges.map(([a,b],i)=>segment(pos[a],pos[b],matching?(M.includes(i)?"picked":""):
      chosen.has(a)||chosen.has(b)?"hit":"near gone")).join("");
    const vertices=pos.map((xy,i)=>{
      const on=matching?M.some(j=>edges[j].includes(i)):chosen.has(i);
      return vertex(xy,i,on?"selected":"",matching?"":action("cover",i,"顶点 "+i,on));
    }).join("");
    svg(cycle?360:340,cycle?320:300,paths+vertices);
    modes.innerHTML=button("mode",0,"点覆盖",!matching)+button("mode",1,"最大匹配",matching);
    tools.innerHTML=matching?"":button("op","start","恢复")+button("op","none","清空");
    info.classList.toggle("fail",!matching&&uncovered.length>0);
    const label=uncovered.length?"未覆盖的边　"+uncovered.map(([a,b])=>a+"−"+b).join("，"):
      chosen.size===3?"最小点覆盖":minimal?"极小点覆盖":"还可删去一个顶点。";
    info.innerHTML=matching?"<b>α′ = "+M.length+"</b>　"+M.map(j=>edges[j].join("−")).join("，"):
      '<b>所选顶点　'+set(selected)+'</b><div>'+label+'</div>';
    caption.textContent=matching?"α′ = "+M.length+"　β = 3":"点选顶点，将它加入点覆盖或从中删去。虚线表示尚未覆盖的边。";
  }
  function petersen(){
    const {edges,chosen:groups}=data.petersen;
    const pos=seq(10).map(i=>{
      const a=i*2*Math.PI/5,r=i<5?174:84;
      return [200+r*Math.sin(a),200-r*Math.cos(a)];
    });
    const slots=[round,mode],line=e=>edges[e].join("−");
    const tag=e=>Number(groups[round].includes(e))+2*Number(groups[mode].includes(e));
    const part=seq(edges.length).sort((a,b)=>tag(a)-tag(b));
    const paths=part.map(e=>{
      const [i,j]=edges[e];
      return segment(pos[i],pos[j],["","picked","other","common"][tag(e)]);
    }).join("");
    const common=part.at(-1);
    svg(400,370,paths+pos.map((p,i)=>vertex(p,i,edges[common].includes(i)?"neighbor":"")).join(""));
    const pickers=slots.map((s,i)=>'<span class="pairPick"><b>'+["第一组","第二组"][i]+'</b>'+
      seq(6).map(j=>button(i?"second":"first",j,"M"+sub(j+1),s===j)).join("")+'</span>');
    modes.innerHTML="";
    tools.innerHTML=pickers.join("");
    info.classList.remove("fail");
    info.innerHTML='<b>公共边　'+line(common)+'</b>'+slots.map(i=>'<div>M'+sub(i+1)+' = '+
      set(groups[i].map(line))+'</div>').join("");
    caption.textContent="从六个完备匹配中任选两个。两种颜色分别标出所选匹配，加粗的线段表示它们的公共边。";
  }
  function wheel(){
    const {edges,sets}=data.wheel,vs=seq(6),S=vs.filter(i=>chosen.has(i)),T=vs.filter(i=>!chosen.has(i));
    const pos=vs.map(i=>{
      const a=(i-2)*Math.PI*2/5;
      return i?[180+146*Math.sin(a),178-146*Math.cos(a)]:[180,178];
    });
    const label=i=>"x"+sub(i);
    const conflict=([a,b])=>chosen.has(a)&&chosen.has(b),bad=edges.filter(conflict);
    const more=T.filter(i=>!edges.some(e=>e.includes(i)&&e.some(x=>chosen.has(x))));
    const paths=edges.map(e=>segment(pos[e[0]],pos[e[1]],conflict(e)?"near gone":
      mode&&e.some(i=>chosen.has(i))?"hit":"")).join("");
    const nodes=pos.map((p,i)=>vertex(p,label(i),(mode?!chosen.has(i):chosen.has(i))?"selected":"",
      action("vertex",i,label(i),mode?!chosen.has(i):chosen.has(i)),23)).join("");
    svg(360,330,paths+nodes);
    modes.innerHTML=button("mode",0,"S",!mode)+button("mode",1,"补集",!!mode);
    tools.innerHTML=button("preset",0,"选轮心")+button("preset",1,"选两点")+button("op","none","清空");
    const names=a=>set(a.map(label)),detail=bad.map(e=>e.map(label).join("−")).join("，");
    const kind=S.length===sets[1].length?"最大独立集":more.length?"独立集":"极大独立集";
    const cover=S.length===sets[1].length?"最小点覆盖":more.length?"点覆盖":"极小点覆盖";
    const status=bad.length?(mode?"未覆盖的边　":"选中的相邻点　")+detail:
      mode?cover:!S.length?"空集不符合教材对独立集的非空要求。":kind+(more.length?"　可加入 "+names(more):"");
    info.classList.toggle("fail",!!bad.length||!mode&&!S.length);
    info.innerHTML="<b>"+(mode?"V ∖ S = "+names(T):"S = "+names(S))+"</b><div>"+status+"</div>";
    caption.textContent="点选顶点来改变 S，切换到补集可查看点覆盖。";
  }
  function completion(){
    const {edges,M,U,covers}=data.completion;
    const pos=seq(8).map(i=>[i<4?44:184,36+80*(i%4)]).concat([[373,76],[373,196]]);
    const name=i=>X(i),edge=i=>edges[i].map(name).join("−");
    const take=M.concat(seq(edges.length).filter(i=>!M.includes(i)&&chosen.has(i)));
    const missing=U.filter(i=>!take.some(j=>edges[j].includes(i)));
    const paths=edges.map(([a,b],i)=>{
      const line=cls=>segment(pos[a],pos[b],cls);
      return M.includes(i)?line("picked"):'<g'+action("link",i,edge(i),chosen.has(i))+'>'+
        line(chosen.has(i)?"added":"hit gone")+line("wide")+'</g>';
    }).join("");
    const nodes=pos.map((p,i)=>vertex(p,name(i),missing.includes(i)?"neighbor":"selected","",23)).join("");
    svg(412,314,paths+nodes);
    modes.innerHTML=button("finish",0,"匹配",!chosen.size)+covers.map((B,i)=>
      button("finish",i+1,"补边方案"+["一","二"][i],take.length===B.length&&B.every(e=>take.includes(e)))).join("");
    tools.innerHTML=seq(edges.length).filter(i=>!M.includes(i)).map(i=>button("link",i,edge(i),chosen.has(i))).join("");
    const status=missing.length?(chosen.size?"未覆盖的顶点":"非饱和点")+"　"+set(missing.map(name)):
      take.length===covers[0].length?"最小边覆盖":"边覆盖　仍可删边";
    info.classList.toggle("fail",!!missing.length&&!!chosen.size);
    info.innerHTML="<b>|M| = "+M.length+"　|M ∪ E′| = "+take.length+"</b><div>"+status+"</div>";
    caption.textContent="点选匹配以外的边，将它加入边集或从中删去。";
  }
  function hungarian(){
    const {graph,log,many}=data.hungarian[fig-18+(fig===21?mode:0)],{n,edges}=graph;
    const steps=log.flatMap(({M,states,path},r)=>states.map(([S,T],i)=>({
      M,r,S,T,next:states[i+1],path:i===states.length-1?path:[]
    })));
    const {M,S,T,path,next,r}=steps[round],end=round===steps.length-1,perfect=M.length===n;
    const N=seq(n).filter(y=>edges.some(([a,b])=>S.includes(a)&&b===y));
    const pos=(x,y)=>[29+370*x/(n-1),y?204:31];
    const edge=(i,cls)=>segment(pos(edges[i][0],0),pos(edges[i][1],1),cls);
    const line=path.map((e,i)=>i%2?X(edges[e][0]):Y(edges[e][1]));
    if(path.length)line.unshift(X(edges[path[0]][0]));
    const covered=seq(n).filter(x=>!S.includes(x)).map(X).concat(T.map(Y));
    const points=[S,T].map((a,j)=>seq(n).map(i=>vertex(pos(i,j),j?Y(i):X(i),
      perfect?"selected":a.includes(i)?j?"neighbor":"selected":"")).join("")).join("");
    const lines=seq(edges.length).map(i=>edge(i,"")).join("")+M.map(i=>edge(i,path.includes(i)?"common":"picked")).join("")+
      path.filter(i=>!M.includes(i)).map(i=>edge(i,"other")).join("");
    svg(428,235,lines+points);
    modes.innerHTML=fig===21?button("search",0,"单个起点",!many)+button("search",1,"全部起点",many):"";
    tools.innerHTML=button("move","reset","重新开始")+button("move","back","上一步")+
      '<span>第 '+(round+1)+' 步，共 '+steps.length+' 步</span>'+button("move","next",path.length?"沿路换边":"下一步");
    tools.querySelector('[data-move="back"]').disabled=round===0;
    tools.querySelector('[data-move="next"]').disabled=end;
    const facts=["M"+sub(r)+" = "+set(M.map(i=>X(edges[i][0])+Y(edges[i][1])))+"　匹配边数 "+M.length];
    if(!perfect)facts.push("S = "+set(S.map(X))+"　T = "+set(T.map(Y)),"N(S) = "+set(N.map(Y)));
    let note="粗实线表示匹配边。";
    if(next){
      const y=next[1].find(i=>!T.includes(i)),x=next[0].find(i=>!S.includes(i));
      note+="把 "+Y(y)+" 和与它匹配的 "+X(x)+" 分别加入 T 和 S。";
    }else if(path.length){
      facts.push("增广路　"+line.join(" — "));
      note+="虚线表示增广路中将要加入的边。增广后重新搜索。";
    }else if(perfect){
      facts.unshift("完备匹配");
      note="所有顶点均已匹配。";
    }else{
      facts.push("|N(S)| = "+N.length+" < "+S.length+" = |S|　没有完备匹配");
      note="已找到违反 Hall 条件的点集。";
      if(covered.length===M.length){
        facts.push("最大匹配　"+M.length+"　最小点覆盖　"+set(covered));
        note+="点覆盖和匹配的大小相等。";
      }
    }
    info.className=end&&!perfect?"fail":"";
    info.innerHTML=facts.map(f=>"<div>"+f+"</div>").join("");
    caption.textContent=note;
  }
  function difference(){
    const {graph,M,path,cycle,flipped}=data.difference,N=graph.matching;
    const point=(i,j)=>[30+92*i,j?206:32],line=(i,cls)=>{
      const [x,y]=graph.edges[i];
      return segment(point(x,0),point(y,1),cls);
    };
    const name=i=>X(graph.edges[i][0])+Y(graph.edges[i][1]);
    const run=ids=>ids.map((e,i)=>i%2?Y(graph.edges[e][1]):X(graph.edges[e][0]))
      .concat(ids.length%2?Y(graph.edges[ids.at(-1)][1]):X(graph.edges[ids.at(-1)][0])).join(" — ");
    const common=M.filter(e=>N.includes(e)),odd=path.filter(e=>M.includes(e)),fresh=path.filter(e=>!M.includes(e));
    const bg=seq(graph.edges.length).map(i=>line(i,"")).join("");
    const shown=mode===3?flipped:mode===2?path:mode===1?cycle.concat(path):[...new Set([...M,...N])];
    const lines=shown.map(i=>mode===3?line(i,"picked"):
      (M.includes(i)?line(i,"picked"):"")+(N.includes(i)?line(i,"other"):"")).join("");
    const vertices=[X,Y].map((f,j)=>seq(5).map(i=>{
      const on=shown.some(e=>graph.edges[e][j]===i);
      return vertex(point(i,j),f(i),mode===2&&on?"neighbor":mode===1&&!on?"neighbor":
        mode===3||mode===0&&!M.some(e=>graph.edges[e][j]===i)?"selected":"");
    }).join("")).join("");
    modes.innerHTML=["两个匹配","对称差","增广路","换边后"].map((t,i)=>button("mode",i,t,mode===i)).join("");
    tools.innerHTML=mode===2?button("mode",3,"沿增广路换边"):"";
    svg(428,238,(mode===1?"":bg)+lines+vertices);
    info.className="";
    info.innerHTML=["|M| = "+M.length+"　 |M*| = "+N.length+"<div>M ∩ M* = "+set(common.map(name))+"</div>",
      "交错偶圈　"+run(cycle)+"<div>增广路　"+run(path)+"</div><div>孤立点　"+set(common.flatMap(i=>[X(graph.edges[i][0]),Y(graph.edges[i][1])]))+"</div>",
      run(path)+"<div>删去 "+set(odd.map(name))+"　 加入 "+set(fresh.map(name))+"</div>",
      "完备匹配　"+set(flipped.map(name))+"<div>|M △ E(P)| = "+M.length+" + 1 = "+flipped.length+"</div>"][mode];
    caption.textContent=mode===3?"M △ E(P) = (M ∖ E(P)) ∪ (E(P) ∖ M)":
      "粗实线表示 M 中的边，虚线表示 M* 中的边。"+(mode===0?"双色线表示两个匹配的公共边。":"");
  }
  function latin(){
    const rows=data.latin[round].map((row,i)=>row.map((n,j)=>i<3||!chosen.has(j)?n:data.latin[round][7-i][j]));
    const valid=data.latin.findIndex(m=>m[3].every((n,j)=>n===rows[3][j]));
    modes.innerHTML=data.latin.map((_,i)=>button("latin",i,"补法 "+(i+1),i===valid)).join("");
    plot.innerHTML='<table class="latin" aria-label="补成拉丁方"><tbody>'+rows.map((row,i)=>
      "<tr>"+row.map((n,j)=>"<td>"+(i<3?n:
        '<button data-pair="'+j+'" data-row="'+i+'" aria-label="'+n+'，交换第 '+(j+1)+' 列的两个数"'+
        (row.indexOf(n)===row.lastIndexOf(n)?"":' class="duplicate"')+'>'+n+'</button>')+"</td>").join("")+"</tr>"
    ).join("")+"</tbody></table>";
    tools.innerHTML="";
    info.className=valid===-1?"fail":"";
    info.textContent=valid===-1?["第四行","第五行"].filter((_,i)=>new Set(rows[i+3]).size<5)
      .map(t=>t+"有重复的数").join("，")+"。":"补法 "+(valid+1)+"　每一行、每一列都恰好出现 1 至 5 各一次。";
    caption.textContent="点选最后两行中的任一格，可交换该列的两个数。底色标出了同一行中重复的数。";
  }
  function twoArcs(){
    const E=data.twoArcs,V=seq(4),S=V.filter(i=>chosen.has(i));
    if(!chosen.has(round))round=S[0]??0;
    const start=i=>chosen.has(i)&&(mode||i===round);
    const bad=E.some(([x,y])=>chosen.has(x)&&chosen.has(y));
    const left=V.filter(i=>!chosen.has(i)&&!E.some(([x,y])=>y===i&&start(x)));
    const pos=V.map(i=>[65+(i%2)*234,40+Math.floor(i/2)*86]);
    const arrows='<defs><marker id="matchTip" markerUnits="userSpaceOnUse" markerWidth="10" markerHeight="10" '+
      'refX="9" refY="5" orient="auto"><path d="M0 0L10 5L0 10Z" fill="context-stroke"/></marker></defs>';
    const paths=E.map(([x,y])=>segment(pos[x],pos[y],chosen.has(x)&&chosen.has(y)?"near gone":
      start(x)?"picked":"hit",true)).join("");
    const nodes=V.map(i=>vertex(pos[i],i,chosen.has(i)?"selected":left.includes(i)?"neighbor":"",
      action("vertex",i,i,chosen.has(i)))).join("");
    svg(364,166,arrows+paths+nodes);
    modes.innerHTML=button("mode",0,"固定起点",!mode)+button("mode",1,"分别选起点",!!mode);
    tools.innerHTML=(!mode&&S.length?"<span>起点</span>"+S.map(i=>button("round",i,i,i===round)).join(""):"")+
      button("op","start","恢复");
    info.classList.toggle("fail",bad||left.length>0);
    const status=!S.length?"空集不符合教材对独立集的非空要求。":bad?"有弧相连，所选集合不独立。":
      left.length?"未能到达的集外顶点　"+set(left):"所有集外顶点均可到达。";
    info.innerHTML="<b>S = "+set(S)+"</b><div>"+status+"</div>";
    caption.textContent="点选顶点来改变 S。固定起点时，只从 S 中所选的一点出发。分别选起点时，可以从 S 中任一点出发。";
  }
  function torus(){
    const num=([i,j])=>i*4+j,name=v=>Math.floor(v/4)+","+(v%4);
    const cells=data.torus.points.flat(),coord=c=>c*94+51;
    const covered=new Set([...chosen].flatMap(v=>cells[v].map(num)));
    const missing=seq(16).filter(v=>!covered.has(v));
    const pos=seq(16).map(v=>[coord(v%4),coord(Math.floor(v/4))]);
    const paths=cells.map((near,v)=>near.slice(1).map(num).map(u=>{
      const on=chosen.has(v)||chosen.has(u);
      const [x,y]=pos[v],[a,b]=pos[u],wrap=Math.abs(x-a)+Math.abs(y-b)>94;
      if(!wrap&&v>u)return "";
      return segment([x,y],wrap?[x+Math.sign(x-a)*48,y+Math.sign(y-b)*48]:[a,b],
        (on?"picked":"")+(wrap?" gone":""));
    }).join("")).join("");
    const nodes=pos.map((p,i)=>vertex(p,name(i),chosen.has(i)?"selected":covered.has(i)?"":"neighbor",
      action("vertex",i,name(i),chosen.has(i)),27)).join("");
    svg(384,384,paths+nodes);
    modes.innerHTML=button("op","start","取最小控制集")+button("op","none","清空");
    tools.innerHTML="";
    info.classList.toggle("fail",!!missing.length);
    info.innerHTML="<b>|S| = "+chosen.size+"　γ = "+data.torus.solution.length+"</b><div>"+
      (missing.length?"未控制的顶点　"+missing.map(v=>"("+name(v)+")").join(" "):"已控制全部顶点")+"</div>";
    caption.textContent="点选顶点可将它加入或移出 S。每行、每列的首尾两点相邻。虚线表示连接到另一端的边。";
  }
  function longerCircle(){
    const [edges,[rim,tour]]=data.change[round],j=round+2;
    const labels={0:"xᵢ",1:"yᵢ",[j]:"xⱼ",[j+1]:"yⱼ",9:"u",10:"v"};
    const pos=seq(9).map(i=>{
      const a=i<=j?(-1+2*i/j)*1.36:1.36+(2*Math.PI-2.72)*(i-j)/(9-j);
      return [191+161*Math.cos(a),191+161*Math.sin(a)];
    }).concat([[445,90],[445,292]]);
    const path=i=>{
      const [a,b]=edges[i],old=rim.includes(i),kept=tour.includes(i);
      const cls=mode===0?(old?"picked":""):mode===1?(old?(kept?"hit":"near gone"):"added"):
        kept?(old?"picked":"added"):"";
      return segment(pos[a],pos[b],cls);
    };
    const nodes=pos.map((p,i)=>vertex(p,labels[i]||"",i===0||i===j?"selected":i===1||i===j+1?"neighbor":"",
      "",labels[i]?19:9)).join("");
    svg(490,382,seq(edges.length).map(path).join("")+nodes);
    modes.innerHTML=["原圈","换边","新圈"].map((v,i)=>button("mode",i,v,i===mode)).join("");
    tools.innerHTML="<span>沿圈从 xᵢ 到 xⱼ 的距离</span>"+seq(data.change.length).map(i=>
      button("round",i,i+2,i===round)).join("");
    info.classList.remove("fail");
    info.innerHTML="<b>圈长　"+[rim.length,rim.length+" → "+tour.length,tour.length][mode]+"</b>"+
      (mode===1?"<div>− xᵢyᵢ − xⱼyⱼ ＋ yᵢyⱼ ＋ xᵢuvxⱼ</div>":"");
    caption.textContent=(mode===1?"虚线表示删去的边。":"")+"新圈先沿圈外的路从 xᵢ 到 xⱼ，再沿原圈反向走到 yᵢ，经 yⱼ 回到 xᵢ。";
  }
  function draw(){
    if(fig<4)hall();else if(fig===4)cubic();else if(fig===5)factors();else if(fig<9)covers();else if(fig===9)petersen();
    else if(fig===10)barrier();else if(fig===11)wheel();else if(fig===12)completion();else if(fig===13)longerCircle();
    else if(fig===14)twoArcs();else if(fig===15)torus();else if(fig===16)difference();else if(fig===17)latin();else hungarian();
  }
  function reset(){
    pick=[1,1,1];
    chosen=new Set(fig===14?data.twoArcs.map(e=>e[0]):fig===15?data.torus.solution.map(([i,j])=>i*4+j):
      fig<4?data.hall[fig].S:fig>=6&&fig<9?data.cover.sets[fig-6]:[0]);round=0;
  }
  function start(){
    mode=fig===3?0:fig===2&&!["thm-5.1.1"].includes(id)?2:1;
    if(id==="eq-5.1.4"&&fig===0)mode=2;
    if(fig>=6&&fig<9)mode=0;
    if(fig===10)mode=id==="text-5.1-barrier"?1:id==="text-5.1-attach"?2:3;
    reset();
    if(fig===11){
      mode=0;
      chosen=new Set(data.wheel.sets[id==="def-5.2-p226-3"||id==="cor-5.2.1.2"?1:0]);
    }
    if(fig===12||fig===17)chosen.clear();
    if(fig>=13)mode=0;
    if(fig===21&&["text-5.3-many","problem-5.3.4"].includes(id))mode=1;
    draw();
  }
  select.value=fig;select.onchange=()=>{fig=+select.value;start();};
  const panel=$("matchPanel");
  panel.onkeydown=e=>{
    if(e.target.matches('g[role="button"]')&&(e.key===" "||e.key==="Enter")){
      e.preventDefault();e.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
    }
  };
  panel.onclick=e=>{
    const el=e.target.closest('button,g[role="button"]');
    if(!el)return;
    const d=el.dataset,key=Object.keys(d)[0],val=d[key];
    if(key==="mode")mode=+val;
    else if(key==="move")round=val==="reset"?0:round+(val==="back"?-1:1);
    else if(key==="search"){mode=+val;round=0;}
    else if(key==="latin"){round=+val;chosen.clear();}
    else if(key==="round")round=+val;
    else if(key==="choose")pick[Math.floor(+val/3)]=+val%3;
    else if(key==="order")round=+val;
    else if(key==="preset")chosen=new Set(data.wheel.sets[+val]);
    else if(key==="finish")chosen=new Set(+val?data.completion.covers[+val-1].filter(i=>!data.completion.M.includes(i)):[]);
    else if(key==="first"){if(+val===mode)mode=round;round=+val;}
    else if(key==="second"){if(+val===round)round=mode;mode=+val;}
    else if(key==="op"){
      if(val==="start")reset();else chosen=new Set(val==="all"?seq(data.hall[fig].n):[]);
    }else if(chosen.has(+val))chosen.delete(+val);else chosen.add(+val);
    const restore=document.activeElement===el;
    draw();
    if(restore)panel.querySelector(el.tagName+'[data-'+key+'="'+val+'"]'+(key==="pair"?'[data-row="'+d.row+'"]':""))?.focus({preventScroll:true});
  };
  start();
}

const descentViews={"problem-4.7.6":0,"text-4.7-tri":0,"def-4.7-p209-1":0,
  "problem-4.7.7":1,"text-4.7-stair":1,"text-4.7-floor":1,"def-4.7-p209-2":1};
function descentPanel(box){
  const label=box?"截面高度":"邻块边长";
  return '<figure id="descentPanel" class="viz"><div class="vizBar">'+
    '<label for="descentRange">'+label+'</label><input type="range" id="descentRange" '+
    (box?'min="0" max="6" step="0.5" value="3"':'min="3" max="10" step="1" value="4"')+'>'+
    '<output id="descentSize" for="descentRange"></output>'+
    (box?'<button id="floorScale" aria-pressed="true">查看完整底面</button>':'')+
    '</div><div id="descentPlot"></div><div id="descentText" aria-live="polite"></div>'+
    '<figcaption>'+(box?'底面上的 21 个正方形各自向上延伸成一个立方体。图中仅显示这 21 个立方体在所选高度的水平截面。虚线标出最小块的位置。':'图中只画出推理用到的局部。')+'</figcaption></figure>';
}
function initDescent(box){
  const range=$("descentRange"),plot=$("descentPlot"),note=$("descentText"),size=$("descentSize");
  let zoom=true;
  function tri(q){
    const pt=([x,y])=>[64+34*(x+y/2),325-34*y*Math.sqrt(3)/2];
    const poly=(coords,label,active)=>{
      const [x,y]=pt(coords.reduce(([a,b],[c,d])=>[a+c/3,b+d/3],[0,0]));
      return '<g class="'+(active?"small":"")+'"><polygon points="'+coords.map(pt).join(" ")+'"/>'+
        '<text x="'+x+'" y="'+y+'">'+label+'</text></g>';
    };
    plot.innerHTML='<svg viewBox="0 0 474 356" role="img" aria-label="s = 6, q = '+q+'">'+
      '<path class="more" d="M'+pt([-2.5,2.5])+'L'+pt([0,0])+'H'+pt([10,0])[0]+'"/>'+
      poly([[0,0],[6,0],[0,6]],'s = 6',q===6)+
      poly([[6,0],[6-q,q],[6,q]],'q = '+q,q<=6)+
      (q>6?poly([[0,6],[-3,6],[0,3]],'3',true):"")+'</svg>';
    note.textContent=q===6?"两块面积相等":q<6?"q < s　第一个邻块较小":"q > s　第二个邻块较小";
  }
  function floor(z){
    const {w,pieces}=db.flows.tiling.figures[1];
    const [a,b,c]=pieces.reduce((t,p)=>t[2]<p[2]?t:p);
    const d=zoom?c*7:w,ox=zoom?a-3*c:0,oy=zoom?b-3*c:0,k=392/d;
    const cells=pieces.filter(([x,y,s])=>s>=z&&x<ox+d&&y<oy+d&&x+s>ox&&y+s>oy);
    const rect=(x,y,s)=>'<rect x="'+(4+(x-ox)*k)+'" y="'+(4+(y-oy)*k)+'" width="'+s*k+'" height="'+s*k+'"/>';
    const cell=([x,y,s])=>{
      const left=Math.max(x,ox),right=Math.min(x+s,ox+d),top=Math.max(y,oy),bottom=Math.min(y+s,oy+d);
      const m=4+((left+right)/2-ox)*k,n=4+((top+bottom)/2-oy)*k;
      const r=Math.min(21,k*Math.min(right-left,bottom-top)*0.57);
      return '<g class="'+(s===c?"small":"")+'"><title>'+s+'</title>'+rect(x,y,s)+
        (r>=10?'<text x="'+m+'" y="'+n+'" style="font-size:'+r+'px">'+s+'</text>':"")+'</g>';
    };
    plot.innerHTML='<svg viewBox="0 0 400 400" role="img" aria-label="图 4.30 · z = '+z+'">'+
      cells.map(cell).join("")+'<g class="trace">'+rect(a,b,c)+'</g></svg>';
    note.textContent="最小块的棱长为 "+c+"。它四周的立方体仍高出它的顶面。";
    $("floorScale").textContent=zoom?"查看完整底面":"放大最小块附近";
    $("floorScale").setAttribute("aria-pressed",String(zoom));
  }
  function draw(){
    const r=+range.value;
    size.value=(box?"z":"q")+" = "+r;
    (box?floor:tri)(r);
  }
  if(box)$("floorScale").onclick=()=>{zoom=!zoom;draw()};
  range.oninput=draw;
  draw();
}
const levelViews=new Set(["problem-4.7.4","text-4.7-levels","text-4.7-search","text-4.7-harmonic"]);
function levelPanel(){
  return '<figure id="levelPanel" class="viz"><div class="vizBar">'+
    '<label>顶点数 <select id="levelOrder"><option value="0">全部</option><option>4</option><option>5</option><option>6</option></select></label>'+
    '<button id="levelPrev">上一个</button><select id="levelCase" aria-label="候选图"></select><button id="levelNext">下一个</button></div>'+
    '<div id="levelGrid"><div id="levelPlot"></div><div id="levelList" role="group" aria-label="选择弧"></div></div>'+
    '<div id="levelResult" aria-live="polite"></div>'+
    '<figcaption>圆内是顶点编号，下方是整数解。选择一条弧，查看终点与起点的纵坐标之差相同的所有弧。解中的纵坐标未必严格递增，这类候选图也无法给出所需的剖分。</figcaption></figure>';
}
function initLevels(){
  const rows=db.flows.tiling.candidates,sel=$("levelCase"),size=$("levelOrder");
  const list=$("levelList"),plot=$("levelPlot");
  const format=n=>String(n).replace("-","−");
  function show(current){
    const [edges,y]=rows[+sel.value],n=y.length,values=edges.map(([a,b])=>y[b]-y[a]);
    const d=values[current??values.findIndex((v,j)=>values.lastIndexOf(v)>j)];
    const total=values.filter(v=>v===d).length;
    const pts=y.map((_,j)=>{
      const a=2*Math.PI*j/n-Math.PI/2+(n===4?Math.PI/4:0);
      return [208+153*Math.cos(a),201+153*Math.sin(a)];
    });
    function vertex([x,t],j){
      const active=edges.some((e,i)=>values[i]===d&&e.includes(j));
      return '<g class="'+(active?'now':'')+'" transform="translate('+x+' '+t+')">'+
        '<circle r="39"/><text y="-12">'+j+'</text><text class="depth" y="14">y='+y[j]+'</text></g>';
    }
    function arc([a,b],i){
      const [x,z]=pts[a],[u,v]=pts[b],r=Math.hypot(x-u,z-v),dx=(u-x)/r,dy=(v-z)/r;
      const tx=u-41*dx,ty=v-41*dy;
      return '<g data-gap="'+i+'" class="'+(values[i]===d?'now':'')+'"><title>'+a+' → '+b+' · '+format(values[i])+'</title>'+
        '<path d="M'+(x+40*dx)+' '+(z+40*dy)+'L'+(tx-8*dx)+' '+(ty-8*dy)+'"/>'+
        '<polygon points="'+[[tx,ty],[tx-14*dx-6*dy,ty-14*dy+6*dx],[tx-14*dx+6*dy,ty-14*dy-6*dx]].join(" ")+'"/></g>';
    }
    const ids=edges.map((_,i)=>i).sort((a,b)=>Number(values[a]===d)-Number(values[b]===d));
    plot.innerHTML='<svg role="img" aria-label="候选图与纵坐标" viewBox="0 0 416 422">'+
      ids.map(i=>arc(edges[i],i)).join("")+pts.map(vertex).join("")+'</svg>';
    list.innerHTML=edges.map(([a,b],i)=>'<button data-gap="'+i+'" aria-pressed="'+(values[i]===d)+'"><b>'+a+' → '+b+
      '</b><span>'+y[b]+' − '+y[a]+' = '+format(values[i])+'</span></button>').join("");
    $("levelResult").textContent=(total>1?total+" 条弧的差值同为 ":"只有这一条弧的差值为 ")+format(d);
  }
  function filter(){
    sel.innerHTML=rows.map(([,y],j)=>!+size.value||y.length===+size.value?
      '<option value="'+j+'">候选图 '+(j+1)+'</option>':"").join("");
    if(!+size.value)sel.value=String(rows.findIndex(([,y])=>y.length===6&&y.every((v,i)=>!i||v>y[i-1])));
    show();
  }
  const step=k=>{sel.selectedIndex=(sel.selectedIndex+k+sel.length)%sel.length;show();};
  $("levelPrev").onclick=()=>step(-1);
  $("levelNext").onclick=()=>step(1);
  size.onchange=filter;
  sel.onchange=()=>show();
  list.onclick=plot.onclick=e=>{
    const el=e.target.closest("[data-gap]");
    if(!el)return;
    show(+el.dataset.gap);
    if(el.tagName==="BUTTON")list.children[+el.dataset.gap].focus({preventScroll:true});
  };
  filter();
}


const tileViews={
  "def-4.7-p204-1":0,"def-4.7-p204-2":0,"def-4.7-p204-3":1,"def-4.7-p204-4":2,
  "text-4.7-figure429":0,"text-4.7-figure430":1,"text-4.7-figure431":2,"text-4.7-minimum":1,
  "text-4.7-sprague55":3,"text-4.7-tutte26":4,"text-4.7-wilson25":5,
  "text-4.7-seeds":6,"text-4.7-scales":10,"text-4.7-pool":10,"text-4.7-sprague":10,
  "def-4.7-p205-1":2,"def-4.7-p206-1":2,"def-4.7-p206-2":11,"text-4.7-current":2,
  "eq-4.7.1":2,"eq-4.7.2":11,"eq-4.7.3":11,"eq-4.7.4":11,"eq-4.7.5":11,
  "text-4.7-matrix":11,"text-4.7-cramer":11,"text-4.7-unique":11,"text-4.7-figure432":11,
  "text-4.7-double":11,"ex-4.7":11,"problem-4.7.1":2,"problem-4.7.2":11,
  "text-4.7-dehn":2,"problem-4.7.3":10,"problem-4.7.5":2,
  "thm-4.7.1":12,"text-4.7-null":12,"text-4.7-grid":2,"text-4.7-connect":2,
  "text-4.7-work":11,"text-4.7-cover":11
};
function tileTable(id){
  const first=id.endsWith("42"),rows=db.flows.tiling.counts[first?0:1];
  const labels=first?["阶数","教材所列","已证下界"]:["阶数","数目"];
  const note=first?'按相似关系计数。9 至 16 阶已证为精确数目。17、18 阶是否还有其他相似类，仍待证明。'+
    '<a href="#text-4.7-framelower">查看 13 至 18 阶的剖分</a>':'表中各数均已证为下界。是否还有其他相似类，仍待证明。';
  return '<figure class="viz tileCounts"><div><table>'+labels.map((s,i)=>
    '<tr><th scope="row">'+s+'</th>'+rows.map(v=>'<td>'+(i===2?(v[0]===18?110381:v[1]):v[i])+'</td>').join("")+'</tr>').join("")+
    '</table></div><figcaption>'+note+'</figcaption></figure>';
}
function tilePanel(){
  const labels=["图 4.29 · 33 × 32","图 4.30 · 112 × 112","图 4.31(a) · 69 × 61","Sprague · 55 阶",
    "Tutte · 26 阶","Wilson · 25 阶","820 × 504 · 14 阶","820 × 504 · 16 阶","154 × 154 · 22 阶",
    "253 × 253 · 24 阶","逐步拼接","图 4.32(b) · 66 × 64","流量为零的弧"];
  return '<figure id="tilePanel" class="viz"><div class="vizBar"><select id="tileFigure" aria-label="选择剖分">'+
    labels.map((s,i)=>'<option value="'+i+'">'+s+'</option>').join("")+'</select>'+
    '<button id="tileZoom" aria-pressed="false">放大选中部分</button><button id="tileMode">弧号</button></div>'+
    '<div id="tileSteps" class="vizBar"><button id="tilePrev">上一步</button><b id="tileStep"></b>'+
    '<button id="tileNext">下一步</button></div><div id="tileBoth"><div id="tilePlot"></div><div id="tileNet"></div></div>'+
    '<div id="tileInfo"></div><div class="vizBar">'+
    '<button id="tileBefore">上一个</button><select id="tileIndex" aria-label="选择正方形或弧"></select>'+
    '<button id="tileAfter">下一个</button></div><div id="tileRead" aria-live="polite"></div>'+
    '<details id="tileEq"><summary>系数矩阵与右端项</summary><div id="tileMatrix"></div>'+
    '横线以上为删去收点所在行的关联矩阵 K，以下为基本圈矩阵 C。选中一列可查看对应的弧。</details>'+
    '<figcaption id="tileHint"></figcaption></figure>';
}
function tileAssembly(seeds,n){
  const d=3542;
  const scale=(pieces,k)=>pieces.map(p=>p.map(v=>v*k));
  const flip=ps=>ps.map(([x,y,s])=>[y,x,s]);
  const move=(ps,a,b)=>ps.map(([x,y,s])=>[x+a,y+b,s]);
  let {w,h}=seeds[0], [a,b]=seeds.slice(0,2).map(t=>scale(t.pieces,d));
  for(let i=0;i<n;i++){
    const grow=(ps,t)=>flip(ps).concat(move(scale(t.pieces,w*(d/t.w)),d*h,0));
    a=grow(a,seeds[2]);
    b=grow(b,seeds[3]);
    [w,h]=[w+h,w];
  }
  const W=w*d,H=h*d;
  return {w:W+H,h:W+H,d,pieces:a.concat([[W,0,H],[0,H,W]],move(flip(b),W,H))};
}
function initTiles(id){
  const {figures,seeds,lines,zero}=db.flows.tiling;
  const sel=$("tileFigure"),idx=$("tileIndex"),plot=$("tilePlot");
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let n=1,zoom=false,tiling,sorted;
  sel.value=String(tileViews[id]);
  const panel=$("tilePanel"),net=$("tileNet"),eq=$("tileEq");
  const sub=i=>"₁₂₃₄₅₆₇₈₉"[i];
  let numbers=false;
  const network=()=>({2:lines[0],11:lines[1],12:zero})[sel.value];
  function diagram(i){
    const b=+sel.value===11,data=network(),z=data===zero;
    panel.classList.toggle("withNet",!!data);
    net.hidden=$("tileInfo").hidden=$("tileMode").hidden=!data;
    eq.hidden=!b;
    if(!data)return;
    const {order,ends,amounts,p}=data,e=i<0?amounts.indexOf(0):order[i],[u,v]=ends[e];
    const name=j=>z?String(j):b?"x"+sub(j):["x","x₁","x₂","x₃","x₄","y"][j];
    const pts=z?[[230,38],[230,365],[53,202],[407,202]]:b?[[228,38],[52,154],[98,354],[231,211],[403,154],[360,354]]:
      [[228,38],[50,209],[222,148],[406,195],[257,262],[228,365]];
    const arc=([a,c],j)=>{
      const [x,y]=pts[a],[m,k]=pts[c],d=Math.hypot(m-x,k-y),dx=(m-x)/d,dy=(k-y)/d;
      const ix=m-29*dx,iy=k-29*dy,mx=(x+m)/2,my=(y+k)/2;
      return '<g data-current="'+j+'" class="'+(j===e?"now":"")+'"><title>a'+sub(j)+' · '+name(a)+' → '+name(c)+' · '+amounts[j]+'</title>'+
        '<path d="M'+x+' '+y+'L'+ix+' '+iy+'"/><polygon points="'+[[ix,iy],[ix-14*dx-6*dy,iy-14*dy+6*dx],[ix-14*dx+6*dy,iy-14*dy-6*dx]].join(" ")+'"/>'+
        '<rect x="'+(mx-17)+'" y="'+(my-16)+'" width="34" height="32" rx="8"/>'+
        '<text x="'+mx+'" y="'+my+'">'+(numbers?"a"+sub(j):amounts[j])+'</text></g>';
    };
    const vertex=([x,y],j)=>'<g class="pole '+(j===u||j===v?"now":"")+'"><circle cx="'+x+'" cy="'+y+'" r="28"/>'+
      '<text x="'+x+'" y="'+(y-10)+'">'+name(j)+'</text><text x="'+x+'" y="'+(y+11)+'">'+p[j]+'</text></g>';
    net.innerHTML='<svg viewBox="0 0 460 403" role="img" aria-label="'+(z?"流量为零的弧":b?"图 4.32(b)":"图 4.31(c)")+'">'+
      ends.map(arc).join("")+pts.map(vertex).join("")+'</svg>';
    $("tileMode").textContent=numbers?"流量":"弧号";
    $("tileInfo").textContent="a"+sub(e)+"　"+name(u)+" → "+name(v)+"　"+p[u]+" − "+p[v]+" = "+amounts[e];
    if(b){
      const row=(cells,j)=>'<tr'+(j===5?' class="divider"':'')+'><th scope="row">'+
        (j<5?name([0,1,5,3,4][j]):"C"+sub(j-5))+'</th>'+cells.map((t,a)=>
        '<td data-current="'+a+'" class="'+(a===e?"now":"")+'">'+(t<0?"−1":t)+'</td>').join("")+'<td>'+(j===0?66:0)+'</td></tr>';
      $("tileMatrix").innerHTML='<table><thead><tr><th></th>'+order.map((_,a)=>
        '<th scope="col" class="'+(a===e?"now":"")+'"><button data-current="'+a+'">a'+sub(a)+'</button></th>').join("")+
        '<th>σ</th></tr></thead><tbody>'+[...data.K,...data.C].map(row).join("")+'</tbody></table>';
    }
    if(z){
      $("tileHint").textContent="顶点旁的数字表示顶点势。弧 2→3 两端的势相同，流量为零，没有对应的正方形。其余四条弧各对应一个单位正方形。";
      return;
    }
    $("tileHint").textContent+="顶点旁的数字表示高度。点选一条弧或一个小正方形，即可查看两者的对应关系。";
  }
  function choose(e){
    const t=e.target.closest("[data-current]");
    if(!t)return;
    const list=network().order;
    idx.value=String(list.indexOf(+t.dataset.current));
    show();
    if(t.tagName==="BUTTON")eq.querySelector('button[data-current="'+t.dataset.current+'"]').focus({preventScroll:true});
  }
  net.onclick=eq.onclick=choose;
  $("tileMode").onclick=()=>{numbers=!numbers;show();};

  function show(){
    const {w,h,pieces,d=1}=tiling,i=+idx.value,[x,y,s]=pieces[i]||[0,0,0];
    $("tileZoom").disabled=i<0;
    if(i<0)zoom=false;
    const val=(a,b=d)=>a%b===0?String(a/b):(a/gcd(a,b))+"/"+(b/gcd(a,b));
    const a=Math.max(w,h),span=Math.min(a,Math.min(3.5*s,1.65*s+.08*a)),pad=(zoom?span:a)/120;
    const lo=(m,v)=>Math.max(0,Math.min(v+(s-span)/2,Math.max(m-span,0)));
    const view=zoom?[lo(w,x),lo(h,y),Math.min(span,w),Math.min(span,h)]:[0,0,w,h];
    const [l,t,vw,vh]=view,scale=Math.max(vw,vh),px=v=>512*v/scale;
    const label=([u,v,z],j)=>{
      if(u+z<l||u>l+vw||v+z<t||v>t+vh)return "";
      const name=val(z),font=Math.min(scale/23,z*1.2/(name.length+1));
      const can=font>scale/41&&u+z/2>=l&&u+z/2<=l+vw&&v+z/2>=t&&v+z/2<=t+vh;
      return '<g data-square="'+j+'" data-coords="'+[u,v,z].join(",")+'" class="'+(i===j?"focused":"")+'"><title>边长 '+name+' · ('+val(u)+', '+val(v)+')</title>'+
        '<rect x="'+px(u-l)+'" y="'+px(v-t)+'" width="'+px(z)+'" height="'+px(z)+'" vector-effect="non-scaling-stroke"/>'+
        (can?'<text x="'+px(u+z/2-l)+'" y="'+px(v+z/2-t)+'" font-size="'+px(font)+'">'+name+'</text>':"")+'</g>';
    };
    plot.innerHTML='<svg role="img" aria-label="'+sel.selectedOptions[0].textContent+'" viewBox="'+
      [-pad,-pad,vw+2*pad,vh+2*pad].map(px).join(" ")+'">'+pieces.map(label).join("")+
      (i<0?"":'<rect class="locator" x="'+px(x-l)+'" y="'+px(y-t)+'" width="'+px(s)+'" height="'+px(s)+'" vector-effect="non-scaling-stroke"/>'+
      (s<scale/25?'<circle cx="'+px(x+s/2-l)+'" cy="'+px(y+s/2-t)+'" r="'+px(scale/38)+'" vector-effect="non-scaling-stroke"/>':""))+'</svg>';
    $("tileZoom").textContent=zoom?"恢复全图":"放大选中部分";
    $("tileZoom").setAttribute("aria-pressed",String(zoom));
    const metrics=[["阶",pieces.length],["宽 × 高",val(w)+" × "+val(h)],i<0?["流量",0]:["边长",val(s)],
      i<0?["对应的正方形","无"]:["左上角","("+val(x)+", "+val(y)+")"],["面积之和",val(pieces.reduce((a,p)=>a+p[2]**2,0),d*d)]];
    $("tileRead").innerHTML=metrics.map(([k,v])=>'<span>'+k+' <b>'+v+'</b></span>').join("");
    $("tileHint").textContent=(+sel.value===10?"上方和下方各有一个矩形，分别补上一个正方形。为了便于比较，图中保留了缩放为单位正方形之前的尺寸。":"")+
      "左上角为原点，横坐标向右增大，纵坐标向下增大。点选正方形查看边长和位置。";
    diagram(i);
  }
  function load(){
    const i=+sel.value;
    tiling=i===12?zero.square:i===10?tileAssembly(seeds,n):i===11?{w:66,h:64,pieces:figures[0].pieces.map(p=>p.map(v=>2*v))}:[...figures,...seeds][i];
    eq.open=i===11&&(id.startsWith("eq-")||id==="ex-4.7");
    $("tileSteps").hidden=i!==10;
    $("tileStep").textContent="第 "+n+" 步";
    $("tilePrev").disabled=n===0;
    $("tileNext").disabled=n===6;
    const {pieces,d=1}=tiling;
    sorted=pieces.map((_,j)=>j).sort((a,b)=>pieces[a][2]-pieces[b][2]);
    if(i===12)sorted.unshift(-1);
    idx.innerHTML=sorted.map(j=>{
      if(j<0)return '<option value="-1">a₅ · 流量为 0</option>';
      if(i===12)return '<option value="'+j+'">a'+sub(j)+' · 边长 1</option>';
      const s=pieces[j][2],f=gcd(s,d);
      return '<option value="'+j+'">边长 '+(s/f)+(f===d?"":"/"+(d/f))+'</option>';
    }).join("");
    zoom=false;
    show();
  }
  const jump=step=>{idx.selectedIndex=(idx.selectedIndex+step+sorted.length)%sorted.length;show();};
  plot.onclick=e=>{const g=e.target.closest("[data-square]");if(g){idx.value=g.dataset.square;show();}};
  $("tileZoom").onclick=()=>{zoom=!zoom;show();};
  $("tilePrev").onclick=()=>{n--;load();};
  $("tileNext").onclick=()=>{n++;load();};
  $("tileBefore").onclick=()=>jump(-1);
  $("tileAfter").onclick=()=>jump(1);
  sel.onchange=load;
  idx.onchange=show;
  load();
}

const postViews=new Set(["thm-4.6.1","ex-4.6.1","def-4.6-p198-4","problem-4.6.2","ex-4.6.2",
  "text-4.6-figure423","text-4.6-figure425","text-4.6-figure426","text-4.6-figure427","text-4.6-counts",
  "problem-4.6.3","text-4.6-pieces","def-4.6-p200-1","def-4.6-p201-1","text-4.6-copies"]);
const undirectedMailViews=new Set(["def-4.6-p202-1","problem-4.6.1","problem-4.6.4","problem-4.6.5",
  ...["detour","live","repeat","toggle","pair","cycles"].map(k=>"text-4.6-"+k)]);
function initUndirectedPost(id){
  const fleury=["def-4.6-p202-1","problem-4.6.1","text-4.6-detour","text-4.6-live"].includes(id);
  const d=fleury?db.flows.post.fleury:db.flows.post.guan,{ends,steps,choices,w,price,extra}=d;
  const cycles=fleury?[]:d.cycles.slice().sort((a,b)=>a.length-b.length);
  const route=steps.map(([i,t])=>t?ends[i].slice().reverse():ends[i]);
  const points=fleury?[[44,224],[262,292],[398,156],[330,40],[330,408],[616,224]]:
    [[44,206],[244,206],[416,206],[330,42],[330,370],[616,206]];
  const v=i=>"x"+"₁₂₃₄₅₆"[i],name=i=>ends[i].map(v).join("—"),sum=l=>l.reduce((a,i)=>a+w[i],0);
  const metric=(a,b)=>'<span>'+a+' <b>'+b+'</b></span>',N=steps.length;
  let k=0,c=0,mode=["problem-4.6.4","text-4.6-cycles","text-4.6-toggle"].includes(id)?2:
    ["text-4.6-repeat","text-4.6-pair"].includes(id)?1:0;
  $("postName").textContent=fleury?"习题 4.6.1":"习题 4.6.5";
  const buttons=["postA","postB","postC"];
  if(fleury){
    $("postA").textContent="转到第 9 步";
    $("postA").onclick=()=>{k=8;draw();};
    $("postB").hidden=$("postC").hidden=$("postDetails").hidden=true;
    if(id==="text-4.6-detour")k=8;
  }else{
    buttons.forEach((key,j)=>{
      $(key).textContent=["最优邮路","重复边","逐圈核对"][j];
      $(key).onclick=()=>{mode=j;draw();};
    });
    $("postBar").insertAdjacentHTML("afterend",'<div class="vizBar" id="postCircles">'+
      '<button id="postBefore">上一个圈</button><select id="postCycle" aria-label="选择圈"></select>'+
      '<button id="postAfter">下一个圈</button></div>');
    const menu=$("postCycle");
    menu.innerHTML=cycles.map((l,i)=>'<option value="'+i+'">'+(i+1)+' / '+cycles.length+'</option>').join("");
    menu.onchange=()=>{c=+menu.value;draw();};
    $("postBefore").onclick=()=>{c=(c+cycles.length-1)%cycles.length;draw();};
    $("postAfter").onclick=()=>{c=(c+1)%cycles.length;draw();};
    $("postDetails").querySelector("thead tr").innerHTML="<th>边</th><th>权</th><th>势差的绝对值</th><th>重复次数</th>";
    $("postProof").textContent="顶点势　"+price.map((p,i)=>v(i)+" = "+p).join("，");
    $("postDetails").querySelector("tbody").innerHTML=ends.map(([a,b],i)=>
      '<tr'+(extra.includes(i)?' class="active"':'')+'><td>'+name(i)+'</td><td>'+w[i]+'</td><td>'+
      Math.abs(price[a]-price[b])+'</td><td>'+Number(extra.includes(i))+'</td></tr>').join("");
    $("postDetails").open=id==="text-4.6-pair";
  }
  function draw(){
    const B=cycles[c],moving=mode===0,here=k?route[k-1][1]:0;
    if(!fleury){
      buttons.forEach((s,j)=>$(s).setAttribute("aria-pressed",String(j===mode)));
      $("postCircles").hidden=mode!==2;
      $("postCycle").value=c;
    }
    $("postBar").hidden=!moving;
    const current=fleury&&k<N?choices[k]:[],good=current.filter(t=>t[2]).map(t=>t[0]),
      skip=current.filter(t=>!t[2]).map(t=>t[0]);
    const lines=[],labels=[],ord=steps.map(t=>t[0]);
    const list=moving?ord:ends.map((_,i)=>i);
    list.forEach((i,j)=>{
      const [a,b]=ends[i],[x,y]=points[a],[u,z]=points[b],dx=u-x,dy=z-y,len=Math.hypot(dx,dy);
      const rep=extra?.includes(i),copy=moving?j!==ord.indexOf(i):rep;
      const active=moving?(fleury?good.includes(i):j<k):mode===1?rep:B.includes(i);
      const pick=fleury?skip.includes(i):moving?j===k-1:mode===2&&active&&rep;
      const style=[copy?"copy":"",active?"seen branch":"",pick?"now":"",
        fleury&&j<k?"walked":"",mode===2&&!active?"outside":""].join(" ");
      const off=moving&&rep?(copy?26:-26):0,ox=-off*dy/len,oy=off*dx/len;
      const xy=t=>[x+dx*t+4*t*(1-t)*ox,y+dy*t+4*t*(1-t)*oy];
      const forward=moving&&route[j][0]===a,t=forward?1-35/len:35/len,[tx,ty]=xy(t);
      const angle=Math.atan2(dy+4*(1-2*t)*oy,dx+4*(1-2*t)*ox)*180/Math.PI+(forward?0:180);
      const label=fleury?j+1:w[i],bw=String(label).length*13+10,desc=name(i)+"　"+label;
      const attr=' class="'+style+'" data-post-arc="'+j+'"';
      lines.push('<g'+attr+'><title>'+desc+'</title><path d="M'+x+' '+y+'Q'+((x+u)/2+2*ox)+' '+((y+z)/2+2*oy)+' '+u+' '+z+'"/>'+
        (moving&&j===k-1?'<polygon points="-9,-6 9,0 -9,6" transform="translate('+tx+' '+ty+') rotate('+angle+')"/>':'')+'</g>');
      const [px,py]=xy(.5);
      labels.push('<g'+attr+' transform="translate('+px+' '+py+')"><title>'+desc+'</title><rect x="'+(-bw/2)+
        '" y="-15" width="'+bw+'" height="30" rx="5"/><text>'+label+'</text></g>');
    });
    const vertices=points.map(([x,y],i)=>'<g class="vertex '+(moving&&here===i?"current":"")+
      '" transform="translate('+x+' '+y+')"><circle r="23"/><text>'+v(i)+'</text></g>');
    $("postGraph").innerHTML='<svg viewBox="0 0 660 '+(fleury?448:412)+'" role="img" aria-label="'+
      $("postName").textContent+'">'+lines.join("")+labels.join("")+vertices.join("")+'</svg>';
    $("postGraph").querySelectorAll("[data-post-arc]").forEach(g=>g.onclick=()=>{
      const j=+g.dataset.postArc;
      if(moving)k=j+1;
      else {
        const start=mode===2?c+1:0;
        c=(start+cycles.map((_,i)=>cycles[(start+i)%cycles.length]).findIndex(l=>l.includes(j)))%cycles.length;
        mode=2;
      }
      draw();
    });
    $("postK").textContent=k+" / "+N;
    $("postReset").disabled=$("postPrev").disabled=!k;
    $("postEnd").disabled=$("postNext").disabled=k===N;
    if(moving){
      $("postRead").innerHTML=metric("当前顶点",v(here))+metric("已走边数",k)+
        (fleury?"":metric("累计权",sum(ord.slice(0,k)))+metric("总权",sum(ord)));
      const info=fleury?(k===N?"回到起点，所有边恰好走过一次。":
        (current.length===1?"只剩一条边可选　":"可选的边　")+good.map(name).join("、")+
        (skip.length?"<br>暂不选的割边　"+skip.map(name).join("、"):"")):
        k?route[k-1].map(v).join(" → ")+"　权 "+w[ord[k-1]]:"起点　"+v(0);
      $("postOrder").innerHTML='<strong>'+info+'</strong>'+(k?'<div>'+[0,...route.slice(0,k).map(t=>t[1])].map(v).join(" → ")+'</div>':"");
      $("postHint").textContent=(fleury?"边上的数字表示行走次序。":"边上的数字是权，虚线表示新增的副本。")+"点选一条边可跳到经过它的那一步。";
    }else if(mode===1){
      $("postRead").innerHTML=metric("原图",sum(list))+metric("重复边",sum(extra))+metric("总权",sum(ord));
      $("postOrder").textContent=extra.map(name).join("，");
      $("postHint").textContent="点选一条边，查看经过它的圈。";
    }else{
      const shared=B.filter(i=>extra.includes(i)),total=sum(B),part=sum(shared);
      const walk=[ends[B[0]][0]],left=new Set(B);
      while(left.size){
        const a=walk.at(-1),i=[...left].find(j=>ends[j].includes(a));
        if(i===undefined)break;
        walk.push(ends[i].find(v=>v!==a));left.delete(i);
      }
      $("postRead").innerHTML=metric("圈权",total)+metric("圈中重复边的权之和",part)+
        metric("改变重复边集后增加的权",total-2*part);
      $("postOrder").innerHTML='<strong>'+walk.map(v).join(" — ")+'</strong><div>2 × '+part+' ≤ '+total+'</div>';
      $("postHint").textContent="加粗的边组成当前选取的圈，其中虚线表示重复边。点选一条边，查看经过它的圈。";
    }
  }
  for(const [btn,step] of [["postReset",()=>0],["postPrev",()=>k-1],["postNext",()=>k+1],["postEnd",()=>N]])
    $(btn).onclick=()=>{k=step();draw();};
  $("postZoom").onclick=()=>$("postZoom").setAttribute("aria-pressed",String($("postScroll").classList.toggle("zoom")));
  draw();
}

function postPanel(){
  return '<figure class="viz" id="postPanel"><div class="vizBar" id="postModes"><strong id="postName"></strong>'+
    '<button id="postA"></button><button id="postB"></button><button id="postC"></button>'+
    '<button id="postZoom" aria-controls="postScroll" aria-pressed="false">×2</button></div>'+
    '<div id="postScroll"><div id="postGraph"></div></div><div id="postBar" class="vizBar">'+
    '<button id="postReset">从头开始</button><button id="postPrev">上一步</button><span id="postK"></span>'+
    '<button id="postNext">下一步</button><button id="postEnd">走完</button></div>'+
    '<div id="postRead" aria-live="polite"></div><div id="postOrder"></div>'+
    '<details id="postDetails"><summary>重复次数与顶点势</summary><div id="postProof"></div>'+
    '<table><thead><tr><th>原弧</th><th>权</th><th>势差</th><th>重复次数</th></tr></thead><tbody></tbody></table></details>'+
    '<figcaption id="postHint"></figcaption></figure>';
}
function initPost(id){
  const sets=db.flows.post;
  const key=id==="problem-4.6.3"?"extra":id==="problem-4.6.2"?"exercise":
    ["thm-4.6.1","ex-4.6.1","def-4.6-p198-4"].includes(id)?"book":"balance";
  const d=sets[key], {tour,ends,w,tree}=d, weighted=!!w;
  const pts={
    book:[[432,182],[330,38],[222,236],[52,370],[608,370]],
    exercise:[[88,74],[572,74],[572,392],[88,392],[330,233]],
    extra:[[72,50],[588,50],[72,416],[588,416],[216,233],[444,233]]
  };
  const points=pts[key]||pts.book;
  const modes=weighted?["原图","新增弧","最优邮路"]:["选弧次序","行走次序"];
  const sub=i=>String(i).replace(/[0-9]/g,n=>"₀₁₂₃₄₅₆₇₈₉"[n]),v=i=>"x"+sub(i+1),arc=i=>"a"+sub(i+1);
  const name=i=>ends[i].map(v).join("→"),sum=l=>l.reduce((a,b)=>a+b,0);
  let mode=!weighted?0:["text-4.6-figure423","text-4.6-figure426"].includes(id)?0:
    ["text-4.6-figure425","text-4.6-pieces","text-4.6-counts"].includes(id)?1:2;
  let k=0,sel=-1;
  $("postDetails").hidden=!weighted;
  $("postName").textContent={book:"图 4.21",exercise:"习题 4.6.2",extra:"习题 4.6.3"}[key]||"";
  if(w){
    $("postProof").textContent="顶点势　"+d.price.map((p,i)=>v(i)+" = "+p).join("，").replaceAll("-","−");
    $("postDetails").querySelector("tbody").innerHTML=ends.map(([x,y],i)=>
      '<tr'+(d.copies[i]?' class="active"':'')+'><td>'+name(i)+'</td><td>'+w[i]+'</td><td>'+
      String(d.price[y]-d.price[x]).replace("-","−")+'</td><td>'+d.copies[i]+'</td></tr>').join("");
  }
  const controls=["postA","postB","postC"];
  controls.forEach((s,i)=>{
    const b=$(s);b.hidden=!modes[i];b.textContent=modes[i]||"";
    b.onclick=()=>{mode=i;k=0;sel=-1;draw();};
  });
  function draw(){
    const moving=!weighted||mode===2,back=!weighted&&mode===0, detailed=key==="balance"&&mode===1;
    const shown=back?tour.slice(tour.length-k):tour.slice(0,k);
    const here=k?ends[shown[back?0:k-1]][back?0:1]:0;
    const last=back?tour.length-k:k-1;
    const entries=weighted&&moving?tour:ends.map((_,i)=>i);
    const title=key==="balance"?["图 4.23","图 4.25","图 4.28"][mode]:$("postName").textContent;
    $("postName").textContent=title;
    controls.forEach((s,i)=>$(s).setAttribute("aria-pressed",String(i===mode)));
    const lines=[],texts=[],groups={};
    entries.forEach((i,j)=>{
      const a=ends[i].slice().sort((u,v)=>u-v).join("-");
      (groups[a]??=[]).push(j);
    });
    entries.forEach((i,j)=>{
      const [a,b]=ends[i], [x,y]=points[a],[u,z]=points[b],dx=u-x,dy=z-y,len=Math.hypot(dx,dy);
      const order=weighted?j:tour.indexOf(i), n=groups[[Math.min(a,b),Math.max(a,b)].join("-")];
      const first=tour.indexOf(i), copy=weighted&&moving&&j!==first;
      const at=n.indexOf(j), curve=at-(n.length-1)/2;
      let off=curve*(a<b?1:-1)*46;
      if(key==="book"||key==="balance"){
        if(a===3&&b===4)off=key==="book"?(3-at)*43:at*43;
        if(a===1&&b===3)off=78;
        if(a===4&&b===1)off=83;
        if(a===4&&b===0)off=(at-.5)*54;
        if(a===2&&b===3)off=curve*42;
      }else if(key==="extra"){
        if(a===3&&b===2)off=-(at*41);
        if(a===3&&b===1)off=40;
        if(a===5&&b===3&&moving)off=61-at*39;
        if((a===5&&b===4)||(a===4&&b===5))off=curve*(a<b?1:-1)*41;
      }else if(key==="exercise"&&n.length===2)off*=1.85;
      const ox=-off*dy/len,oy=off*dx/len,xy=t=>[x+dx*t+4*t*(1-t)*ox,y+dy*t+4*t*(1-t)*oy];
      const tip=Math.min(n.length>1 ? .815 : .875,1-34/Math.hypot(len,3.3*off)),[tx,ty]=xy(tip);
      const ang=Math.atan2(dy+4*(1-2*tip)*oy,dx+4*(1-2*tip)*ox)*180/Math.PI;
      const active=moving?(back?order>=tour.length-k:order<k):mode===1&&d.copies[i];
      const picked=moving?k&&order===last:sel===i;
      const style=[copy?"copy":"",tree?.includes(i)?"branch":"",active?"seen":"",picked?"now":""].join(" ");
      const label=moving?arc(weighted?j:i):mode?"+"+d.copies[i]:w[i],bw=String(label).length*12+9;
      const desc=name(i)+"　"+label,attr=' class="'+style+'" data-post-arc="'+j+'"';
      lines.push('<g'+attr+'><title>'+desc+'</title><path d="M'+x+' '+y+'Q'+((x+u)/2+2*ox)+' '+((y+z)/2+2*oy)+' '+u+' '+z+
        '"/><polygon points="-9,-6 8,0 -9,6" transform="translate('+tx+' '+ty+') rotate('+ang+')"/></g>');
      if(mode===1&&weighted&&!d.copies[i])return;
      const [px,py]=xy(.5);
      texts.push('<g'+attr+' transform="translate('+px+' '+py+')"><title>'+desc+'</title><rect x="'+(-bw/2)+'" y="-15" width="'+bw+
        '" height="30" rx="5"/><text>'+label+'</text></g>');
    });
    const vertices=points.map(([x,y],i)=>'<g class="vertex '+(moving&&here===i?"current":"")+'" transform="translate('+
      x+' '+y+')"><circle r="23"/><text>'+v(i)+'</text></g>');
    const h=key==="exercise"?466:key==="extra"?530:535;
    $("postGraph").innerHTML='<svg viewBox="0 0 660 '+h+'" role="img" aria-label="'+title+'　'+modes[mode]+'">'+
      lines.join("")+texts.join("")+vertices.join("")+'</svg>';
    $("postGraph").querySelectorAll("[data-post-arc]").forEach(g=>g.onclick=()=>{
      const j=+g.dataset.postArc;
      if(moving){const i=weighted?j:tour.indexOf(j);k=back?tour.length-i:i+1;}
      else sel=j;
      draw();
    });
    $("postBar").hidden=!moving;
    $("postK").textContent=k+" / "+tour.length;
    $("postReset").disabled=$("postPrev").disabled=!k;
    $("postEnd").disabled=$("postNext").disabled=k===tour.length;
    $("postEnd").textContent=back?"选完":"走完";
    const metric=(a,b)=>'<span>'+a+' <b>'+b+'</b></span>';
    $("postRead").innerHTML=moving?metric("当前顶点",v(here))+metric(back?"已选弧数":"已走弧数",k)+
      (weighted?metric("累计权",sum(shown.map(e=>w[e])))+metric("总权",sum(tour.map(i=>w[i]))):""):
      metric(mode?"新增弧":"原弧",mode?sum(d.copies):ends.length)+metric("总权",mode?sum(d.copies.map((m,i)=>m*w[i])):sum(w))+
        (sel<0?"":metric(name(sel),"权 "+w[sel]+"　重复 "+d.copies[sel]+" 次"));
    const route=seq=>[v(ends[seq[0]][0]),...seq.map(i=>v(ends[i][1]))].join(" → ");
    $("postOrder").innerHTML=moving?(k?'<strong>'+arc(weighted?last:tour[last])+'　'+name(tour[last])+
      (weighted?'　权 '+w[tour[last]]:'')+'</strong><div>'+route(shown)+'</div>':"起点　"+v(0)):
      detailed?sets.paths.map((l,i)=>'<div>P'+sub(i+1)+'　'+route(l)+'　权 '+sum(l.map(e=>w[e]))+'</div>').join(""):
      d.rho.map((r,i)=>"ρ("+v(i)+") = "+String(r).replace("-","−")).join("，");
    $("postHint").textContent=moving?(weighted?"虚线表示新增的副本。":"加粗的弧属于支撑外向树。")+
      (back?"先选入弧，再把它接到已有的有向迹之前。":"")+"点选一条弧，查看经过它的步骤。":
      mode?"数字表示各条原弧的重复次数。":"弧上的数字是权。";
  }
  for(const [btn,step] of [["postReset",()=>0],["postPrev",()=>k-1],["postNext",()=>k+1],["postEnd",()=>tour.length]])
    $(btn).onclick=()=>{k=step();draw();};
  $("postZoom").onclick=()=>$("postZoom").setAttribute("aria-pressed",String($("postScroll").classList.toggle("zoom")));
  draw();
}

const priceViews=new Set(["ex-4.5.1","ex-4.5.2","text-4.5-figure420","text-4.5-alternative",
  "problem-4.5.1","problem-4.5.2","problem-4.5.3","text-4.5-implementation","text-4.5-finite",
  "text-4.5-successive","thm-4.5.1","thm-4.5.2","thm-4.5.3","def-4.5-p196-2","def-4.5-p195-1"]);
function pricePanel(){
  return '<figure class="viz" id="pricePanel"><div class="vizBar" id="priceModes">'+
    '<strong id="priceName"></strong><select id="priceCase" aria-label="选择网络"></select>'+
    '<button id="priceBook">教材选圈</button><button id="priceKlein">Klein 算法</button>'+
    '<button id="priceIncrease">逐次增广</button></div><div id="priceScroll"><div id="priceGraph"></div></div>'+
    '<div class="vizBar" id="priceDisplay"><button id="priceFlow">原网络</button><button id="priceAux">辅助图</button>'+
    '<button id="priceZoom" aria-controls="priceScroll" aria-pressed="false">×2</button></div>'+
    '<div id="priceReadout" aria-live="polite"></div><div class="vizBar" id="priceNav">'+
    '<button id="priceFirst">初始流</button><button id="pricePrev">上一步</button><span id="priceIndex"></span>'+
    '<button id="priceNext">下一步</button><button id="priceLast">最优流</button></div>'+
    '<div id="pricePath"></div><div id="priceCheck"><label>按弧查看 <select id="priceArc"></select></label>'+
    '<span id="priceArcInfo"></span></div><details id="priceRows"><summary>各弧的费用、流量与容量</summary>'+
    '<table></table><div id="priceDual"></div></details><figcaption id="priceLegend"></figcaption></figure>';
}
function initPrices(id){
  const exercise=["problem-4.5.2","problem-4.5.3","text-4.5-finite","text-4.5-implementation"].includes(id);
  const sets=db.flows.prices;
  const layouts={
    example:{names:["x","r","z","s","u","w","t","y"],points:[[40,212],[225,42],[254,212],[225,382],[515,42],[486,212],[515,382],[700,212]],
      t:[.48,.52,.52,.5,.30,.69,.30,.30,.5,.48,.5,.5],h:424},
    a:{names:["x","a","b","c","y"],points:[[40,196],[365,46],[225,324],[515,324],[700,196]],
      t:[.5,.5,.5,.5,.5,.5,.5],h:370},
    b:{names:["x","a","b","c","d","e","y"],points:[[40,230],[198,40],[198,420],[308,271],[542,40],[542,420],[700,230]],
      t:[.5,.5,.5,.5,.5,.38,.5,.27,.58,.32,.5,.52,.5],h:460}
  };
  let key=exercise?(id==="text-4.5-finite"?"b":"a"):"example",k=0;
  let mode=["problem-4.5.3","text-4.5-successive"].includes(id)?"successive":
    exercise||id==="text-4.5-alternative"?"klein":"book";
  let aux=["text-4.5-figure420","thm-4.5.2","def-4.5-p195-1","thm-4.5.3"].includes(id);
  let focus=null;
  const selector=$("priceCase"), arc=$("priceArc");
  const minus=v=>String(v).replace("-","−"), signed=v=>v>0?"+"+v:minus(v);
  selector.hidden=!exercise;
  selector.innerHTML='<option value="a">习题 4.5.2 (a)</option><option value="b">习题 4.5.2 (b)</option>';
  selector.value=key;
  $("priceBook").hidden=exercise;
  $("priceKlein").textContent=exercise?"Klein 算法":"另一负圈";
  function show(){
    const {ends,b,c,potential,free}=sets[key], list=sets[key][mode];
    const {f,value,cost,path,gain,rate}=list[k],last=k===list.length-1;
    const {points,names,t,h}=layouts[key], inc=mode==="successive";
    const capacity=i=>free.includes(i)?"∞":c[i],title=i=>ends[i].map(v=>names[v]).join("→");
    const walk=path.length?[ends[path[0][0]][path[0][1]],...path.map(([i,d])=>ends[i][1-d])]:[];
    const status=i=>path.find(s=>s[0]===i)?.[1];
    const cls=d=>d===undefined?"":d?"reverse":"along";
    $("priceName").textContent=exercise?"":aux?"图 4.20":"图 4.19";
    $("priceName").hidden=exercise;
    [["priceBook",mode==="book"],["priceIncrease",inc],["priceKlein",mode==="klein"],
      ["priceFlow",!aux],["priceAux",aux]].forEach(([name,v])=>$(name).setAttribute("aria-pressed",String(v)));
    const lines=[],badges=[];
    for(let i=0;i<ends.length;++i){
      const [a,z]=ends[i], [x,y]=points[a], [u,w]=points[z], dx=u-x,dy=w-y,d=Math.hypot(dx,dy);
      const dirs=aux?[0,1].filter(r=>r?f[i]>0:free.includes(i)||f[i]<c[i]):[0];
      for(const r of dirs){
        const off=dirs.length===1?0:r?-15:15, ox=-off*dy/d,oy=off*dx/d;
        const active=(!aux||status(i)===r)?status(i):undefined;
        const style=cls(active)+(focus===i?" picked":"");
        const label=aux?minus(r?-b[i]:b[i]):f[i]+"/"+capacity(i),width=label.length*13+12;
        const tip=r?34/d:1-34/d,deriv=4*(1-2*tip),curve=t=>4*t*(1-t);
        const ang=Math.atan2(dy+oy*deriv,dx+ox*deriv)*180/Math.PI+(r?180:0);
        const desc=(r?names[z]+"→"+names[a]:title(i))+"　"+label;
        lines.push('<g class="'+style+'" data-price-edge="'+i+'" data-dir="'+r+'"><title>'+desc+
          '</title><path d="M'+x+' '+y+' Q'+((x+u)/2+2*ox)+' '+((y+w)/2+2*oy)+' '+u+' '+w+'"/>'+
          '<polygon points="-9,-6 8,0 -9,6" transform="translate('+(x+ox*curve(tip)+tip*dx)+' '+(y+oy*curve(tip)+tip*dy)+') rotate('+ang+')"/></g>');
        const pos=t[i]+(dirs.length>1?(r ? .05 : -.05):0);
        badges.push('<g class="priceBadge '+style+'" data-price-edge="'+i+'" transform="translate('+
          (x+pos*dx+ox*curve(pos))+' '+(y+pos*dy+oy*curve(pos))+')"><title>'+desc+'</title><rect x="'+(-width/2)+
          '" y="-14" rx="4" width="'+width+'" height="28"/><text>'+label+'</text></g>');
      }
    }
    const vertices=points.map(([x,y],i)=>'<g class="priceVertex '+(walk.includes(i)?"active":"")+
      '" transform="translate('+x+' '+y+')"><circle r="24"/><text>'+names[i]+'</text></g>');
    $("priceGraph").innerHTML='<svg viewBox="0 0 740 '+h+'" role="img" aria-label="'+(exercise?selector.selectedOptions[0].textContent:
      $("priceName").textContent)+(aux?" 辅助图":" 原网络")+'">'+lines.join("")+badges.join("")+vertices.join("")+'</svg>';
    $("priceGraph").querySelectorAll("[data-price-edge]").forEach(el=>el.onclick=()=>{focus=+el.dataset.priceEdge;show();});
    $("priceReadout").innerHTML='<span>当前流量 <b>'+value+'</b></span><span>总费用 <b>'+cost+'</b></span>'+
      (last?'':'<span>可调整量 <b>'+gain+'</b></span>');
    $("priceIndex").textContent=k+" / "+(list.length-1);
    $("priceFirst").disabled=$("pricePrev").disabled=k===0;
    $("priceLast").disabled=$("priceNext").disabled=last;
    $("priceNav").hidden=list.length===1;
    $("pricePath").innerHTML=last?'<strong>最小费用最大流</strong>　辅助图中没有负圈。':
      '<strong>'+(inc?"所选增广路":"所选负圈")+'　'+walk.map(v=>names[v]).join(" → ")+'</strong>'+
      '<div>费用变化　'+gain+' × '+(rate<0?"("+minus(rate)+")":rate)+' = '+signed(gain*rate)+'</div>';
    const idx=focus??path[0]?.[0]??0;
    arc.innerHTML=ends.map((_,i)=>'<option value="'+i+'">'+title(i)+'</option>').join("");
    arc.value=String(idx);
    const slack=i=>free.includes(i)?"∞":c[i]-f[i];
    $("priceArcInfo").textContent="单位费用 "+b[idx]+"　剩余容量　正向 "+slack(idx)+"　反向 "+f[idx];
    $("priceRows").querySelector("table").innerHTML='<thead><tr><th>弧</th><th>单位费用</th><th>流量</th><th>容量</th><th>'+
      (last?"势差":"流量变化")+'</th></tr></thead><tbody>'+ends.map(([a,z],i)=>{
        const change=last?potential[z]-potential[a]:list[k+1].f[i]-f[i];
        return '<tr class="'+cls(status(i))+'"><td>'+title(i)+'</td><td>'+b[i]+'</td><td>'+f[i]+'</td><td>'+
          capacity(i)+'</td><td>'+signed(change)+'</td></tr>';
      }).join("")+'</tbody>';
    $("priceDual").textContent=last?"各顶点的势　"+names.map((s,i)=>s+" = "+potential[i]).join("，")+
      "。势差为终点势减起点势。":"";
    $("priceLegend").textContent=(aux?"辅助图中只画出可用的方向，弧上的数为单位费用。":"弧上标注流量与容量。")+
      (last?"":"加粗的实线表示正向经过，虚线表示反向经过。");
  }
  const reset=()=>{k=0;focus=null;show();};
  selector.onchange=()=>{key=selector.value;reset();};
  $("priceKlein").onclick=()=>{mode="klein";reset();};
  $("priceIncrease").onclick=()=>{mode="successive";reset();};
  $("priceBook").onclick=()=>{mode="book";reset();};
  $("priceFlow").onclick=()=>{aux=false;show();};
  $("priceAux").onclick=()=>{aux=true;show();};
  $("priceFirst").onclick=reset;
  $("priceLast").onclick=()=>{k=sets[key][mode].length-1;focus=null;show();};
  $("priceNext").onclick=()=>{++k;focus=null;show();};
  $("pricePrev").onclick=()=>{--k;focus=null;show();};
  $("priceZoom").onclick=()=>{$("priceZoom").setAttribute("aria-pressed",String($("priceScroll").classList.toggle("zoom")));};
  arc.onchange=()=>{focus=+arc.value;show();};
  show();
}

const sequenceViews=new Set(["text-4.4-figure418","text-4.4-irrational","text-4.4-ratio","problem-4.4.5"]);
function sequencePanel(){
  return '<figure class="viz" id="sequencePanel"><div class="vizBar" id="seqModes"></div>'+
    '<div id="seqGraph"></div><div id="seqValues" aria-live="polite"></div>'+
    '<div class="vizBar" id="seqNav"><button id="seqFirst">初始流</button><button id="seqPrev">上一步</button>'+
    '<span id="seqIndex"></span><button id="seqNext">下一步</button><button id="seqLast">最大流</button></div>'+
    '<div id="seqDetail"></div><figcaption id="seqNote"></figcaption></figure>';
}
function initSequence(id){
  const irr=id==="text-4.4-irrational"||id==="text-4.4-ratio";
  const data=db.flows.labelling[irr?"endless":"alternating"], ends=data.ends;
  const names=irr?["x","u₁","u₂","u₃","v₁","v₂","v₃","y"]:["x","x₁","x₂","x₃","x₄","x₅","x₆","y"];
  const r=(Math.sqrt(5)-1)/2, pow=n=>n===0?"1":n===1?"r":"r<sup>"+n+"</sup>";
  let m=6, k=irr?1:0, fast=false;
  $("seqModes").innerHTML='<strong>'+(irr?"无理数容量":"图 4.18")+'</strong>'+
    (irr?"":'<label>m <select id="seqCap" aria-label="选择容量 m">'+data.cases.map(d=>'<option>'+d.m+'</option>').join("")+'</select></label>')+
    '<button id="seqSlow">'+(irr?"无限增广":"交替选路")+'</button><button id="seqFast">'+(irr?"最大流":"先进先出")+'</button>';
  function display(){
    const sample=irr?null:data.cases[m-1];
    const count=irr?29:fast?2:2*m, end=irr?fast:k===count;
    const path=end?[]:irr?data.paths[k===0?0:1+(k-1)%3]:fast?sample.paths[k]:data.paths[k%2];
    const verts=[0,...path.map(([i,b])=>ends[i][1-b])];
    const f=irr?data.best:fast?sample.fast[k]:data.slow[k];
    const val=irr?(fast?"28":k===0?"0":k===1?"1":"≈ "+(2+r-(1+r)*r**(k-1)).toFixed(7)):fast?k*m:k;
    $("seqFast").setAttribute("aria-pressed",String(fast));
    $("seqSlow").setAttribute("aria-pressed",String(!fast));
    $("seqNav").hidden=irr&&fast;
    $("seqLast").hidden=irr;
    $("seqFirst").disabled=$("seqPrev").disabled=k===0;
    $("seqNext").disabled=$("seqLast").disabled=k===count;
    $("seqIndex").textContent=irr?(k+1)+" / 30":k+" / "+count;
    const pos=irr?[]:[[37,180],[188,57],[370,57],[552,57],[188,303],[370,303],[552,303],[703,180]];
    let height=360;
    if(irr){
      if(fast){
        pos[0]=[52,173];pos[7]=[688,173];
        pos[1]=[370,40];pos[2]=[370,173];pos[3]=[370,306];
        height=426;
      }else if(k===0){
        verts.forEach((v,i)=>{pos[v]=[58+208*i,78];});
        height=156;
      }else{
        [[84,44],[258,44],[612,44],[258,180],[612,180],[612,316],[258,316],[84,316]].forEach((pt,i)=>{pos[verts[i]]=pt;});
      }
    }
    const lines=[],labels=[];
    ends.forEach(([a,b],i)=>{
      const way=path.find(z=>z[0]===i);
      if(irr&&!(fast?f[i]:way))return;
      const [x,y]=pos[a],[u,v]=pos[b],dx=u-x,dy=v-y,d=Math.hypot(dx,dy);
      const bend=irr?(fast&&i===16?448:0):i>=8?106:0;
      const cx=(x+u)/2-dy*bend/d, cy=(y+v)/2+dx*bend/d;
      const mid=t=>[x*(1-t)**2+cx*2*t*(1-t)+u*t*t,y*(1-t)**2+cy*2*t*(1-t)+v*t*t];
      const [ex,ey]=mid(bend>110?.88:.76),[ax,ay]=mid(bend>110?.89:.77);
      const angle=Math.atan2(ay-ey,ax-ex)*180/Math.PI;
      const cl=way?.[1]?"reverse":way||irr&&fast?"along":"";
      const label=irr?(fast?f[i]:i===1?"r":i<3?"1":"6"):f[i]+"/"+sample.c[i];
      const width=15+label.toString().length*13, [lx,ly]=mid(.46);
      lines.push('<g class="'+cl+'" data-seq-edge="'+i+'"><title>'+names[a]+"→"+names[b]+"　"+label+
        '</title><path d="M'+x+' '+y+' Q'+cx+' '+cy+' '+u+' '+v+'"/><polygon points="-8,-6 8,0 -8,6" transform="translate('+
        ex+' '+ey+') rotate('+angle+')"/></g>');
      labels.push('<g class="number '+cl+'" transform="translate('+lx+' '+ly+')"><rect x="'+(-width/2)+
        '" y="-15" rx="5" width="'+width+'" height="30"/><text>'+label+'</text></g>');
    });
    const stops=pos.map(([x,y],i)=>'<g class="vertex '+(!end&&verts.includes(i)?"selected":"")+'" transform="translate('+
      x+' '+y+')"><circle r="23"/><text>'+names[i]+'</text></g>');
    $("seqGraph").innerHTML='<svg viewBox="0 0 740 '+height+'" role="img" aria-label="'+
      (irr?"无理数容量":"图 4.18")+'">'+lines.join("")+labels.join("")+stops.join("")+'</svg>';
    const gain=irr?pow(k):fast?m:1;
    $("seqValues").innerHTML='<span>当前流量 <b>'+val+'</b></span>'+(end?"":'<span>增广量 <b>'+gain+'</b></span>')+
      (irr?(fast?"":'<span>极限 <b>2+r</b></span>'):'<span>标号次数 <b>'+(k+1)+'</b></span>');
    let summary=end?(irr?"":"没有增广路，算法结束。"):"下一条增广路　"+verts.map(v=>names[v]).join(" → ");
    if(!irr){
      summary+='<div>增广次数　'+k+' / '+count+'　最大流　'+2*m+'</div>';
    }else if(!fast){
      const room=j=>{
        if(j===0)return ["1","r","1"];
        const hi=[0,2,1][(j-1)%3], parts=["0","0","0"];
        parts[hi]=pow(j-1);parts[(hi+1)%3]=pow(j);return parts;
      };
      summary+='<table><thead><tr><th>正向剩余容量</th>'+[1,2,3].map(i=>'<th>'+names[i]+'→'+names[3+i]+'</th>').join("")+
        '</tr></thead><tbody>'+[0,1].map(i=>'<tr><th>'+(i?"增广后":"增广前")+'</th>'+room(k+i).map(s=>'<td>'+s+'</td>').join("")+'</tr>').join("")+'</tbody></table>';
    }
    $("seqDetail").innerHTML=summary;
    $("seqNote").textContent=!irr?"弧旁标出流量与容量。正向经过的弧用实线表示，反向经过的弧用虚线表示。箭头表示原弧方向。":
      fast?"沿图中各条路运送相应的流量，恰好用尽发点所有出弧的容量。":
      "图中只画出下一条增广路。三条弧 uᵢ→vᵢ 的容量依次为 1、r、1，直达弧 x→y 的容量为 10，其余弧的容量为 6。只显示前 30 次增广。流量的极限为 2+r，约为 2.618。";
  }
  if(!irr){
    $("seqCap").value=String(m);
    $("seqCap").onchange=()=>{m=+$("seqCap").value;k=0;display();};
  }
  $("seqFast").onclick=()=>{fast=true;if(!irr)k=0;display();};
  $("seqSlow").onclick=()=>{fast=false;if(!irr)k=0;display();};
  $("seqFirst").onclick=()=>{k=0;display();};
  $("seqPrev").onclick=()=>{k--;display();};
  $("seqNext").onclick=()=>{k++;display();};
  $("seqLast").onclick=()=>{k=fast?2:2*m;display();};
  display();
}

function labelPanel(){
  return '<figure class="viz" id="labelPanel"><div class="vizBar" id="labelBar"><strong id="labelName"></strong>'+
    '<button id="labelFirst">初始流</button><select id="labelPass" aria-label="选择标号轮次"></select>'+
    '<button id="labelLast">最大流</button></div><div id="labelScroll"><div id="labelPlot"></div></div>'+
    '<div id="labelReport" aria-live="polite"></div><div class="vizBar" id="labelNav">'+
    '<button id="labelPrev">上一步</button><span id="labelIndex"></span><button id="labelNext">下一步</button><button id="labelZoom" aria-controls="labelScroll" aria-pressed="false">×2</button></div>'+
    '<div class="vizBar" id="labelCompare"><button id="labelBook">先检查 u→y</button><button id="labelScan">按弧号扫描</button></div>'+
    '<div id="labelQueue"></div><div id="labelStamps" class="vizBar" role="group" aria-label="已标号顶点及其标号"></div>'+
    '<div id="labelPath"></div><details id="labelRows"><summary>各弧的流量与容量</summary><table></table></details>'+
    '<figcaption id="labelInfo"></figcaption></figure>';
}
function initLabels(id){
  const all=db.flows.labelling;
  const key=id==="problem-4.4.3"?"cargo":id==="problem-4.4.2"?"small":
    ["text-4.4-capacity","text-4.4-increase"].includes(id)?"wide":"start";
  const {n,ends,c,passes}=all[key], cargo=key==="cargo", small=key==="small";
  const names=cargo?["s","x₁","x₂","a","b","c","d","e","y₁","y₂","y₃","t"]:
    small?["x","a","b","c","d","y"]:["x","r","z","s","u","w","t","y"];
  const pts=cargo?[[36,275],[162,48],[162,502],[336,158],[336,392],[470,275],[604,158],[604,392],
    [778,48],[778,275],[778,502],[904,275]]:small?[[38,184],[212,38],[212,330],[508,38],[508,330],[682,184]]:
    [[35,198],[215,38],[245,198],[215,358],[505,38],[475,198],[505,358],[685,198]];
  const bounds=cargo?"0 0 940 550":small?"0 0 720 368":"0 0 720 396";
  const state=passes.flatMap((p,r)=>p.frames.map((q,k)=>({r,k,q})));
  const endIndex=r=>state.findIndex(s=>s.r===r&&s.k===passes[r].frames.length-1);
  const backward=["ex-4.4.1","eq-4.4.1","problem-4.4.1"].includes(id);
  let at=small||cargo?state.length-1:id==="text-4.4-early"?0:endIndex(backward?1:0);
  let book=true, target=null;
  const selector=$("labelPass"), list=v=>v.map(i=>names[i]).join(", ")||"∅";
  const edge=i=>ends[i].map(v=>names[v]).join("→");
  selector.innerHTML=passes.map((p,i)=>'<option value="'+i+'">第 '+(i+1)+' 次标号</option>').join("");
  function show(){
    const {r,k}=state[at], p=passes[r], f=p.f;
    const compare=key==="start"&&at===endIndex(0);
    const q=compare&&book?all.table:state[at].q;
    const {seen,todo,tags}=q, marked=[...seen,...todo], done=!todo.length;
    const reached=!!tags[n-1], v=target??(reached?n-1:done?0:marked[marked.length-1]);
    const path=[],route=[v];
    for(let u=v;u!==0;){
      const [prev,i,b]=tags[u];
      path.unshift([i,b]);
      route.unshift(prev);
      u=prev;
    }
    const cross=ends.flatMap(([a,b],i)=>marked.includes(a)&&!marked.includes(b)?[i]:[]);
    const val=ends.reduce((s,[a,b],i)=>s+f[i]*(Number(a===0)-Number(b===0)),0);
    $("labelName").textContent=cargo?"习题 4.4.3":small?"习题 4.4.2":key==="wide"?"图 4.17 · 扩容":
      r===0?"图 4.16":id==="ex-4.4.1"&&r===1?"图 4.15":"图 4.17";
    selector.value=String(r);
    $("labelFirst").disabled=$("labelPrev").disabled=at===0;
    $("labelNext").disabled=$("labelLast").disabled=at===state.length-1;
    $("labelIndex").textContent=(at+1)+" / "+state.length;
    $("labelCompare").hidden=!compare;
    $("labelBook").setAttribute("aria-pressed",String(book));
    $("labelScan").setAttribute("aria-pressed",String(!book));
    const lines=[],badges=[];
    const style=i=>{
      const step=path.find(s=>s[0]===i);
      return step?(step[1]?"reverse":"along"):done&&cross.includes(i)?"cut":"";
    };
    ends.forEach(([a,b],i)=>{
      const [x,y]=pts[a],[u,w]=pts[b],dx=u-x,dy=w-y,d=Math.hypot(dx,dy);
      const t=cargo?[.54,.30,.23,.30,.54,.23,.45,.34,.46,.46,.46,.46,.42,.39,.19,.47,.40,.40,.47,.19,.38,.38,.45,.48,.45][i]:
        small&&i===5?.35:!small&&[4,5,6,7].includes(i)?.30:.41;
      const angle=Math.atan2(dy,dx)*180/Math.PI, tip=1-(cargo?39:34)/d;
      const cl=style(i), label=f[i]+"/"+c[i], width=(cargo?13:11)*label.length+12, h=cargo?30:27;
      lines.push('<g data-label-edge="'+i+'" class="'+cl+'"><title>'+edge(i)+'　'+label+'</title>'+
        '<path d="M'+x+' '+y+' L'+u+' '+w+'"/><polygon points="-8,-5 7,0 -8,5" transform="translate('+
        (x+tip*dx)+' '+(y+tip*dy)+') rotate('+angle+')"/></g>');
      badges.push('<g class="badge '+cl+'" transform="translate('+(x+t*dx)+' '+(y+t*dy)+')">'+
        '<rect x="'+(-width/2)+'" y="'+(-h/2)+'" rx="5" width="'+width+'" height="'+h+'"/><text>'+label+'</text></g>');
    });
    const nodes=pts.map(([x,y],i)=>{
      const tag=tags[i],kind=seen.includes(i)?"已扫描":tag?"待扫描":"未标号";
      return '<g transform="translate('+x+' '+y+')" class="stop '+(route.includes(i)&&path.length||done&&tag?"on":tag?"known":"")+
        '"><title>'+names[i]+'　'+kind+'</title><circle r="'+(cargo?25:22)+'"/><text>'+names[i]+'</text></g>';
    });
    $("labelPlot").innerHTML='<svg viewBox="'+bounds+'" class="'+(cargo?"cargo":"")+'" role="img" aria-label="'+
      $("labelName").textContent+'">'+lines.join("")+badges.join("")+nodes.join("")+'</svg>';
    $("labelReport").innerHTML='<span>当前流量 <b>'+val+'</b></span><span>'+(done?'最小割容量 <b>'+
      cross.reduce((k,i)=>k+c[i],0)+'</b>':reached?'增广量 <b>+'+p.gain+'</b>':'已扫描 '+seen.length+' / '+n)+'</span>';
    $("labelQueue").innerHTML='<div>已扫描　'+list(seen)+'</div><div>待扫描　['+(todo.length?list(todo):'')+']</div>';
    $("labelStamps").innerHTML=marked.map(i=>{
      const [u,,b,a]=tags[i];
      return '<button data-label="'+i+'" aria-pressed="'+(i===v)+'">'+names[i]+' '+(i===0?"(−,∞)":"("+names[u]+(b?"⁻":"⁺")+","+a+")")+'</button>';
    }).join("");
    $("labelStamps").querySelectorAll("button").forEach(el=>el.onclick=()=>{
      target=+el.dataset.label;
      show();
      $("labelStamps").querySelector('[data-label="'+target+'"]').focus({preventScroll:true});
    });
    const summary=[];
    if(path.length){
      summary.push((v===n-1?"增广路":"标号路")+"　"+route.map(i=>names[i]).join(" → ")+"　可调整量 "+tags[v][3]);
      summary.push(path.map(([i,b])=>edge(i)+(b?" 反向":" 正向")+" "+(b?f[i]:c[i]-f[i])).join("，"));
    }
    if(done){
      summary.push("发点侧 {"+list(marked.slice().sort((a,b)=>a-b))+"}　割中的弧 "+cross.map(edge).join("、"));
      if(cargo)summary.push("运出　x₁ "+f[20]+"，x₂ "+f[21]+"　收到　y₁ "+f[22]+"，y₂ "+f[23]+"，y₃ "+f[24]);
    }
    $("labelPath").innerHTML=summary.map(s=>'<div>'+s+'</div>').join("");
    $("labelRows").querySelector("table").innerHTML="<thead><tr><th>原弧</th><th>流量</th><th>容量</th><th>正向</th><th>反向</th></tr></thead><tbody>"+
      ends.map((_,i)=>'<tr class="'+style(i)+'"><td>'+edge(i)+'</td><td>'+f[i]+'</td><td>'+c[i]+'</td><td>'+(c[i]-f[i])+'</td><td>'+f[i]+'</td></tr>').join("")+"</tbody>";
    $("labelInfo").textContent=(cargo?"添加的发点和收点分别为 s 和 t。":"")+(done?"队列已空，收点未标号。":"")+
      "选取已标号的顶点，查看从发点到它的路。弧旁的数为流量与容量。虚线表示逆着原弧的方向走，箭头仍指向原弧的终点。";
  }
  function move(i){at=i;target=null;show();}
  $("labelZoom").onclick=()=>{
    const zoom=$("labelScroll").classList.toggle("zoom");
    $("labelZoom").setAttribute("aria-pressed",String(zoom));
    $("labelZoom").textContent=zoom?"还原":"×2";
  };
  $("labelPrev").onclick=()=>move(at-1);
  $("labelNext").onclick=()=>move(at+1);
  $("labelFirst").onclick=()=>move(0);
  $("labelLast").onclick=()=>move(state.length-1);
  $("labelBook").onclick=()=>{book=true;move(at);};
  $("labelScan").onclick=()=>{book=false;move(at);};
  selector.onchange=()=>move(endIndex(+selector.value));
  show();
}

function flowPanel(){
  return '<figure class="viz" id="flowPanel"><div class="vizBar" id="flowModes"></div>'+
    '<div id="flowPlot"></div><div id="flowPaths"></div><div class="vizBar" id="flowCuts">'+
    '<button id="flowPrevious">上一个</button><select id="flowSide" aria-label="选择发点侧的顶点集"></select>'+
    '<button id="flowNext">下一个</button><button id="flowMin">最小割</button></div>'+
    '<div id="flowTotals" aria-live="polite"></div><div id="flowArcs"></div><details id="flowRows"><summary>流量与容量 · 剩余容量</summary><table></table></details><figcaption id="flowCaption"></figcaption></figure>';
}
function initFlow(id){
  const unit=packingViews.has(id), ex=id==="problem-4.1.1";
  const data=db.flows[unit?"unit":ex?"exercise":"book"], paths=unit?db.flows.packing:[];
  const {cuts,ends,n,c,f,remaining}=data;
  const names=unit?["x","a","b","c","d","e","f","y"]:ex?["x","x₁","x₂","x₃","x₄","y"]:["x","r","z","s","u","w","t","y"];
  const pts=unit?[[32,190],[186,37],[186,190],[186,343],[460,37],[460,190],[460,343],[614,190]]:ex?[[36,174],[204,38],[442,38],[204,310],[442,310],[610,174]]:
    [[34,190],[190,37],[226,190],[190,343],[456,37],[420,190],[456,343],[612,190]];
  const value=cuts.reduce((a,x)=>Math.min(a,x.cap),Infinity);
  const minIndex=cuts.findIndex(x=>unit?x.side.join(",")==="0,1,2,3":x.cap===value);
  const minima=cuts.flatMap((x,i)=>x.cap===value?[i]:[]);
  let focusPath=-1;
  const sideLabel=s=>"{"+s.map(v=>names[v]).join(", ")+"}";
  const edgeLabel=i=>ends[i].map(v=>names[v]).join("→");
  const tab=$("flowModes"),plot=$("flowPlot"),side=$("flowSide");
  let index=minIndex;
  let mode=unit?4:id==="text-4.1-figure42"||id==="eq-4.1.4"||id==="text-4.1-slack"?2:
    id==="text-4.1-support"?3:id==="def-4.1-p164-2"?0:1;
  const modes=["容量","流量与容量","剩余容量","只看正值"];
  if(unit)modes.push("边不交路");
  tab.innerHTML='<strong>'+(unit?"图 4.3":ex?"习题 4.1.1":"图 4.1 与图 4.2")+'</strong>'+
    modes.map((s,i)=>'<button data-flow="'+i+'">'+s+'</button>').join("");
  side.innerHTML=cuts.map((cut,i)=>'<option value="'+i+'">'+(i+1)+' / '+cuts.length+'　'+sideLabel(cut.side)+'</option>').join("");
  const arclist=indices=>indices.length?indices.map(edgeLabel).join("、"):"∅";
  function show(focus){
    const {side:S,arcs,cap}=cuts[index];
    side.value=String(index);
    tab.querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.flow===mode)));
    $("flowMin").setAttribute("aria-pressed",String(cap===value));
    const incoming=ends.flatMap(([a,b],i)=>!S.includes(a)&&S.includes(b)?[i]:[]);
    const flux=es=>es.reduce((r,i)=>r+f[i],0);
    const lines=[], badges=[];
    function arc(i,back){
      const [a,b]=back?[...ends[i]].reverse():ends[i];
      const [x,y]=pts[a],[u,v]=pts[b],dx=u-x,dy=v-y,d=Math.hypot(dx,dy);
      const arcClass=arcs.includes(i)?"out":incoming.includes(i)?"into":"neutral";
      const pi=mode===4?paths.findIndex(path=>path.includes(i)):-1;
      if(mode===4&&(pi<0||(focusPath>=0&&pi!==focusPath)))return;
      const label=mode===4?"P"+["₁","₂","₃"][pi]:mode===0?c[i]:mode===1?f[i]+"/"+c[i]:remaining[i][back?1:0];
      if(mode===3&&!label)return;
      const offset=mode<2||mode===4?0:back?46:10;
      const cx=(x+u)/2-dy*offset/d,cy=(y+v)/2+dx*offset/d;
      const mid=t=>[(1-t)**2*x+2*(1-t)*t*cx+t*t*u,(1-t)**2*y+2*(1-t)*t*cy+t*t*v];
      const at=unit?(back? .52:.41):ex&&!back&&i===5? .22:!ex&&[4,5,6,7].includes(i)?(back? .32:.31):.39;
      const [lx,ly]=mid(at);
      const s=unit? .74:ex&&i===5? .80:!ex&&[4,5,6,7].includes(i)? .75:.70;
      const [mx,my]=mid(s),[nx,ny]=mid(s+.01);
      const angle=Math.atan2(ny-my,nx-mx)*180/Math.PI;
      const cl=arcClass+(mode>=2&&label===0?" zero":"");
      lines.push('<g data-flow-edge="'+i+'" data-back="'+Number(back)+'" class="'+cl+'"><title>'+
        names[a]+"→"+names[b]+"　"+label+'</title><path d="M'+x+' '+y+' Q'+cx+' '+cy+' '+u+' '+v+
        '"/><polygon points="-7,-5 7,0 -7,5" transform="translate('+mx+' '+my+') rotate('+angle+')"/></g>');
      const w=mode===1?38:mode===4?31:22;
      badges.push('<g class="tag '+cl+'" transform="translate('+lx+' '+ly+')"><rect x="'+(-w/2)+
        '" y="-12" rx="5" width="'+w+'" height="24"/><text>'+label+'</text></g>');
    }
    ends.forEach((_,i)=>{arc(i,false);if(mode===2||mode===3)arc(i,true);});
    const nodes=pts.map(([x,y],v)=>{
      const on=S.includes(v),active=v>0&&v<n-1;
      return '<g class="node'+(on?" active":"")+'" transform="translate('+x+' '+y+')"'+
        (active?' tabindex="0" role="button" aria-pressed="'+on+'" aria-label="'+names[v]+' ∈ S" data-fv="'+v+'"':'')+
        '><circle r="20"/><text>'+names[v]+'</text></g>';
    });
    plot.innerHTML='<svg viewBox="0 0 646 '+(ex?348:380)+'" role="group" aria-label="'+modes[mode]+'">'+
      lines.join("")+badges.join("")+nodes.join("")+'</svg>';
    function toggle(v,key){
      index=cuts.findIndex(t=>names.every((_,j)=>t.side.includes(j)===(j===v?!S.includes(j):S.includes(j))));
      show(key?v:0);
    }
    plot.querySelectorAll("[data-fv]").forEach(el=>{
      el.onclick=()=>toggle(+el.dataset.fv,false);
      el.onkeydown=e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();toggle(+el.dataset.fv,true);}};
    });
    if(focus)plot.querySelector('[data-fv="'+focus+'"]').focus({preventScroll:true});
    const pp=$("flowPaths");
    pp.hidden=mode!==4;
    if(mode===4){
      const vertexList=path=>[0,...path.map(i=>ends[i][1])].map(i=>names[i]).join(" → ");
      const label=j=>"P"+["₁","₂","₃"][j];
      const focus=focusPath<0?paths:paths.filter((_,j)=>j===focusPath);
      pp.innerHTML='<div class="vizBar"><button data-pi="-1">全部</button>'+
        paths.map((_,j)=>'<button data-pi="'+j+'">'+label(j)+'</button>').join("")+
        '<button id="flowPrinted">教材所选的割</button></div><div aria-live="polite">'+
        focus.map(path=>'<div><b>'+label(paths.indexOf(path))+'</b>　'+vertexList(path)+'　路长 '+path.length+
          '　出割弧 '+arclist(path.filter(i=>arcs.includes(i)))+
          (path.some(i=>incoming.includes(i))?'　入割弧 '+arclist(path.filter(i=>incoming.includes(i))):'')+'</div>').join("")+'</div>';
      pp.querySelectorAll("[data-pi]").forEach(btn=>{
        btn.setAttribute("aria-pressed",String(+btn.dataset.pi===focusPath));
        btn.onclick=()=>{focusPath=+btn.dataset.pi;show();pp.querySelector('[data-pi="'+focusPath+'"]').focus({preventScroll:true});};
      });
      $("flowPrinted").onclick=()=>{index=minIndex;show();$("flowPrinted").focus({preventScroll:true});};
    }
    if(unit)$("flowMin").textContent="最小割 "+(cap===value?(minima.indexOf(index)+1)+"/":"")+minima.length;
    $("flowTotals").innerHTML='<span>流量　'+flux(arcs)+' − '+flux(incoming)+' = <b>'+value+'</b></span>'+
      '<span>'+(cap===value?"最小割":"割容量")+'　'+(arcs.length>1?arcs.map(i=>c[i]).join(" + ")+" = ":"")+
      '<b>'+cap+'</b>'+'</span>';
    $("flowArcs").innerHTML='<div><b>出割弧</b>　'+arclist(arcs)+'</div><div><b>入割弧</b>　'+arclist(incoming)+'</div>';
    $("flowRows").querySelector("table").innerHTML="<thead><tr><th>a</th><th>f(a)</th><th>c(a)</th><th>f̃(a)</th><th>f̃(a̅)</th></tr></thead><tbody>"+
      ends.map((_,i)=>'<tr class="'+(arcs.includes(i)?"out":incoming.includes(i)?"into":"")+'"><th scope="row">'+edgeLabel(i)+
        "</th><td>"+[f[i],c[i],...remaining[i]].join("</td><td>")+"</td></tr>").join("")+"</tbody>";
    $("flowCaption").textContent="选取中间顶点，可将它移到割的另一侧。"+
      (mode===4?"三条路的弧互不相同，编号表示弧所属的路。选择一条路，可查看它依次经过的顶点和穿过割的弧。":
      mode<2?"实线加粗表示离开 S 的弧，虚线表示进入 S 的弧。"+(mode===1?"流量与容量按 f/c 标注。":""):
      "反向弧可用来减少原弧的流量。颜色按原图中的割划分。");
  }
  tab.querySelectorAll("button").forEach(b=>b.onclick=()=>{mode=+b.dataset.flow;show();});
  side.onchange=()=>{index=+side.value;show();};
  $("flowMin").onclick=()=>{index=unit&&minima.includes(index)?minima[(minima.indexOf(index)+1)%minima.length]:minIndex;show();};
  $("flowPrevious").onclick=()=>{index=(index+cuts.length-1)%cuts.length;show();};
  $("flowNext").onclick=()=>{index=(index+1)%cuts.length;show();};
  show();
}

const contractionViews=new Set(["text-3.1-figure36","text-3.1-shrink","thm-3.1.5"]);
function contractionPanel(){
  return '<figure class="viz" id="shrinkPanel"><div class="vizBar" id="shrinkChoices"></div>'+
    '<div id="shrinkPlots"></div><div id="shrinkStats" aria-live="polite"></div>'+
    '<figcaption>点选 x 的邻点，可切换要收缩的边。粗线表示所选边，同色的两条边合并后保留一条。p 表示合并后的顶点。'+
    ' <a href="#text-3.1-figure35">图 3.5 的两种画法 ↗</a></figcaption></figure>';
}
function initContraction(){
  const original=db.grids.fig34, data=original.contractions, labels=["z₁","z₂","z₃","x","y"];
  const tabs=$("shrinkChoices"), plots=$("shrinkPlots");
  tabs.innerHTML='<strong>图 3.6</strong><span>选择要收缩的边</span>'+[...data].reverse().map(([v])=>
    '<button type="button" data-end="'+v+'">x'+labels[v]+'</button>').join("");
  function show(v,focus=false){
    const [common,f]=data.find(([u])=>u===v)[1];
    tabs.querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.end===v)));
    const reduced=common.length===3?db.grids.fig36five:db.grids.fig36six, merged=f[v];
    const point=([x,y])=>[146+12*x,211-13*y];
    function graph(after){
      const g=after?reduced:original, pts=g.points.map(point);
      const label=u=>after?(u===merged?"p":labels[f.indexOf(u)]):labels[u];
      const marks=after?[merged]:[3,v], neighbors=after?common.map(i=>f[i]):common;
      const line=([a,b])=>{
        const pick=marks.includes(a)&&marks.includes(b);
        const i=neighbors.indexOf(marks.includes(a)?b:marks.includes(b)?a:-1);
        return '<path class="'+(pick?"picked":i<0?"":"pair pair"+i)+'" d="M'+pts[a]+'L'+pts[b]+'"/>';
      };
      const node=([x,y],u)=>{
        const use=!after&&u!==3;
        return '<g transform="translate('+x+' '+y+')" class="'+(marks.includes(u)?"active":"")+'"'+
          (use?' role="button" tabindex="0" data-neighbor="'+u+'" aria-label="x'+labels[u]+
            '" aria-pressed="'+(u===v)+'"':'')+'><circle r="14"/><text>'+label(u)+'</text></g>';
      };
      const caption=(after?"收缩后":"收缩前")+"　"+pts.length+" 个顶点，"+g.edges.length+" 条边";
      return '<div><svg viewBox="0 0 292 237" role="'+(after?"img":"group")+'" aria-label="'+caption+'">'+
        g.edges.map(line).join("")+pts.map(node).join("")+'</svg>'+caption+'</div>';
    }
    plots.innerHTML=graph(false)+graph(true);
    plots.querySelectorAll("[data-neighbor]").forEach(el=>{
      el.onclick=()=>show(+el.dataset.neighbor);
      el.onkeydown=e=>{
        if(e.key==="Enter"||e.key===" "){e.preventDefault();show(+el.dataset.neighbor,true);}
      };
    });
    if(focus)plots.querySelector('[data-neighbor="'+v+'"]').focus({preventScroll:true});
    $("shrinkStats").innerHTML='<span>公共邻点　'+common.map((i,k)=>'<b class="pair'+k+'">'+labels[i]+'</b>').join("、")+
      '</span><span>9 − 1 − '+common.length+' = '+reduced.edges.length+'</span><strong>'+
      (reduced.edges.length===6?"仍是极大平面图":"不是极大平面图")+'</strong>';
  }
  tabs.querySelectorAll("button").forEach(b=>b.onclick=()=>show(+b.dataset.end));
  show(4);
}
const gridViews={
  "def-3.1-p135-1":["grinberg"],"ex-3.1.1":["grinberg"],"eq-3.1.9":["grinberg"],
  "text-3.1-peripheral":["grinberg","augmented"],"def-3.1-p135-4":taitModes,
  "def-3.1-p135-2":taitModes,"ex-3.1.3":["tutte","fragment"],"def-3.1-p135-3":fragmentModes,
  "text-3.1-tait":taitModes,"ex-3.1.2":fragmentModes,"text-3.1-figure312":["tutte","fragment"],
  "text-3.1-figure313":["prism","fragment"],"text-3.1-order38":["prism"],
  "eq-3.1.10":["augmented","fragment"],"eq-3.1.11":["augmented","fragment"],
  "eq-3.1.12":["augmented","fragment"],"eq-3.1.13":["augmented","fragment"],
  "def-3.1-p139-1":crossingModes,"problem-3.1.18":crossingModes,
  "def-3.1-p139-2":sheetModes,"problem-3.1.17":sheetModes,"problem-3.1.9":["octahedron"],
  "text-3.1-figure32":["fig32"],"text-3.1-figure34":["fig34"],"text-3.1-figure35":["fig35"],
  "text-3.1-figure37":["herschel"],"text-1.8-herschel":["herschel"],"text-3.1-triangles":["isolate"],
  "def-3.1-p131-2":["fig34"],"thm-3.1.4":["fig34"],"def-3.1-p132-1":["fig35"],
  "problem-3.1.8":["primal","otherLayer"],"problem-3.1.11":["left","right"]
};
function gridPanel(){
  return '<figure class="viz" id="gridPanel"><div class="vizBar" id="gridTabs"></div>'+
    '<div id="gridPlot"></div><div id="gridPicks" class="vizBar"></div><div id="gridStat" aria-live="polite"></div><figcaption id="gridNote"></figcaption></figure>';
}
function initGrid(modes,id){
  if(db.grids[modes[0]].rims)return initRims(modes,id);
  const tab=$("gridTabs"), plot=$("gridPlot"), stat=$("gridStat");
  const labels={fig32:["x","y","z","w","v","u"],fig34:["z₁","z₂","z₃","x","y"]};
  const titles={left:"左图",right:"右图",primal:"原图",otherLayer:"补图",
    k5:"K₅",k6:"K₆",k33:"K₃,₃",k44:"K₄,₄",k223:"K₂,₂,₃",
    first10:"第一图",second10:"第二图",fan:"第三图"};
  const layers=modes===sheetModes, pair=modes[0]==="primal"||layers;
  let order=10;
  let mode=modes[0],source=false,chosen=mode==="isolate"?3:0;
  const button=(k,v,s)=>'<button data-'+k+'="'+v+'">'+s+'</button>';
  tab.innerHTML=(layers?'<span class="vizBar">'+button("order",8,"K₈")+button("order",9,"K₉")+button("order",10,"K₁₀")+'</span>':"")+
    (modes.length>1?modes.map(k=>button("mode",k,titles[k])).join(""):"")+
    (db.grids[mode].source?'<span class="vizBar">'+button("source",1,"题图画法")+button("source",0,"直线段表示")+'</span>':"");
  tab.querySelectorAll("[data-order]").forEach(b=>b.onclick=()=>{
    order=+b.dataset.order;
    if(order===8&&mode==="fan")mode="first10";
    if(chosen>=order)chosen=0;
    draw();
  });
  tab.querySelectorAll("[data-mode]").forEach(b=>b.onclick=()=>{
    mode=b.dataset.mode;if(!pair)chosen=0;draw();
  });
  tab.querySelectorAll("[data-source]").forEach(b=>b.onclick=()=>{source=!!+b.dataset.source;draw();});
  function draw(){
    const full=db.grids[mode], g=layers?{points:full.points.slice(0,order),
      edges:full.edges.filter(([a,b])=>a<order&&b<order)}:full;
    const pts=source?g.source:g.points, n=pts.length;
    const label=v=>labels[mode]?.[v]??String(v+1);
    const sx=pts.map(p=>p[0]),sy=pts.map(p=>p[1]);
    const map=(a,t,size)=>size*(t-Math.min(...a))/(Math.max(...a)-Math.min(...a));
    const height=n>=8||g.hits?414:326;
    const xy=pts.map(([x,y])=>[24+map(sx,x,472),height-24-map(sy,y,height-48)]);
    tab.querySelectorAll("button").forEach(b=>{
      b.hidden=b.dataset.mode==="fan"&&order===8;
      b.setAttribute("aria-pressed",String(b.hasAttribute("data-order")?order===+b.dataset.order:
        b.hasAttribute("data-mode")?b.dataset.mode===mode:!!+b.dataset.source===source));
    });
    const intersection=([e,f],i)=>{
      const [a,b]=g.edges[e].map(v=>xy[v]),[c,d]=g.edges[f].map(v=>xy[v]);
      const side=p=>(d[0]-c[0])*(p[1]-c[1])-(d[1]-c[1])*(p[0]-c[0]);
      const t=side(a)/(side(a)-side(b));
      const [x,y]=a.map((v,k)=>v+t*(b[k]-v));
      return '<circle data-mark="'+i+'" cx="'+x+'" cy="'+y+'" r="7"/>';
    };
    const hits=g.hits||[], picks=$("gridPicks");
    picks.innerHTML=hits.map((_,i)=>button("hit",i,"交点 "+(i+1))).join("");
    plot.innerHTML='<svg viewBox="0 0 520 '+height+'" role="group" aria-label="选择顶点">'+
      g.edges.map(([a,b])=>'<path data-a="'+a+'" data-b="'+b+'" d="M'+xy[a]+'L'+xy[b]+'"/>').join("")+
      hits.map(intersection).join("")+
      xy.map(([x,y],v)=>'<g data-v="'+v+'" tabindex="0" role="button" aria-label="顶点 '+label(v)+
        '" transform="translate('+x+' '+y+')"><circle r="'+(n>10?12:14)+'"/><text>'+label(v)+'</text></g>').join("")+'</svg>';
    function selectHit(i){
      picks.querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",String(+b.dataset.hit===i)));
      plot.querySelectorAll("[data-mark]").forEach(c=>c.classList.toggle("selected",+c.dataset.mark===i));
      if(i<0)return;
      plot.querySelectorAll("path").forEach((e,j)=>e.classList.toggle("on",hits[i].includes(j)));
      plot.querySelectorAll("[data-v]").forEach(e=>{
        e.setAttribute("aria-pressed","false");e.classList.toggle("neighbor",hits[i].some(j=>g.edges[j].includes(+e.dataset.v)));
      });
      stat.innerHTML='<div>交叉数　<strong>'+hits.length+'</strong></div><div>'+
        hits[i].map(j=>g.edges[j].map(label).join("−")).join("　×　")+'</div>';
    }
    picks.querySelectorAll("[data-hit]").forEach(b=>b.onclick=()=>selectHit(+b.dataset.hit));
    plot.querySelectorAll("[data-mark]").forEach(c=>c.onclick=()=>selectHit(+c.dataset.mark));
    function focus(v){
      chosen=v;
      selectHit(-1);
      const adj=Array.from({length:n},(_,i)=>i).filter(i=>g.edges.some(([a,b])=>a===i&&b===v||a===v&&b===i));
      plot.querySelectorAll("path").forEach(e=>e.classList.toggle("on",+e.dataset.a===v||+e.dataset.b===v));
      plot.querySelectorAll("[data-v]").forEach(e=>{
        e.setAttribute("aria-pressed",String(+e.dataset.v===v));e.classList.toggle("neighbor",adj.includes(+e.dataset.v));
      });
      stat.innerHTML='<div><strong>'+label(v)+'</strong>　('+g.points[v].join(", ")+')　度 '+adj.length+
        '</div><div>邻点　'+(adj.map(label).join("、")||"无")+'</div>';
    }
    plot.querySelectorAll("[data-v]").forEach(e=>{
      e.onclick=()=>focus(+e.dataset.v);
      e.onkeydown=k=>{if(k.key==="Enter"||k.key===" "){k.preventDefault();e.onclick();}};
    });
    const intro=n+" 个顶点，"+g.edges.length+" 条边。";
    $("gridNote").textContent=intro+(layers?"选择一幅图，查看这部分边的平面表示。每条边恰好出现在其中一幅图中。":
      hits.length?"选择交点，查看相交的两条边。选择顶点，查看它的坐标和邻点。":
      "选择顶点，查看它的坐标和邻点。"+(g.source?"切换画法时保留顶点编号。":"")+"坐标取自 Lean 核验的直线段表示。");
    if(hits.length)selectHit(0);else focus(chosen);
  }
  draw();
}
const faceViews=new Set(["text-3.1-figure33","def-3.1-p129-5","def-3.1-p129-6","def-3.1-p129-7",
  "def-3.1-p130-1","def-3.1-p130-2","text-3.1-sides","thm-3.1.2","text-3.1-delete","cor-3.1.3.1","problem-3.1.16"]);
function facePanel(){
  return '<figure class="viz" id="facePanel"><div class="vizBar" id="faceTabs" role="group" aria-label="选择面"></div>'+
    '<div id="facePlot"></div><div id="faceSum"></div><div class="vizBar">'+
    '<button id="facePrev">上一步</button><button id="faceNext">下一步</button>'+
    '<button id="faceAll">显示全部</button></div><div id="faceWalks" aria-live="polite"></div>'+
    '<figcaption>图 3.3　选择一个面，查看构成边界的闭链。边上的“×2”表示这条边在该面的边界上出现两次。</figcaption></figure>';
}
function initFaces(){
  const {ends,sides,walks,degrees}=db.faces;
  const points=[[255,31],[540,146],[141,146],[307,146],[84,146],[255,263],[287,82],[359,117],[425,44],[521,44]];
  const names=[[260,14],[559,141],[129,126],[269,126],[94,120],[254,280],[273,58],[381,114],[422,22],[523,22]];
  const labels=[[407,72],[176,81],[428,130],[410,218],[320,212],[240,196],[175,224],[110,166],[20,104],[214,128],[315,119],[470,65]];
  const outlines=["M255,31L540,146L255,263L141,146Z","M84,146a32,32 0 1 0 -64,0a32,32 0 1 0 64,0Z",
    "M255,31L540,146H141Z","M307,146H540L255,263Q325,211 307,146Z",
    "M307,146Q325,211 255,263Q240,193 307,146Z","M141,146H307Q240,193 255,263Z"];
  const fpos=[[80,57],[51,148],[250,92],[381,174],[281,206],[209,174]];
  const sub=n=>String(n).replace(/[0-9]/g,i=>"₀₁₂₃₄₅₆₇₈₉"[i]);
  const x=v=>"x"+sub(v+1), f=v=>"f"+sub(v), edge=v=>"e"+sub(v+1);
  const tx=([a,b],s,c)=>'<text x="'+a+'" y="'+b+'" class="'+c+'">'+s+'</text>';
  const tabs=$("faceTabs");
  tabs.innerHTML=degrees.map((d,i)=>'<button data-face="'+i+'">'+f(i)+' <b>'+d+'</b></button>').join("");
  let face=0, step=-1;
  const choose=i=>{face=i;step=-1;draw();};
  tabs.querySelectorAll("button").forEach(b=>b.onclick=()=>choose(+b.dataset.face));
  function draw(){
    const routes=walks[face], len=degrees[face];
    tabs.querySelectorAll("button").forEach((b,i)=>b.setAttribute("aria-pressed",String(face===i)));
    const steps=routes.flatMap(([start,es])=>es.map(([e,v],i)=>[e,i?es[i-1][1]:start,v]));
    const [current,,dest]=steps[step]||[];
    const exterior=face===0;
    const shade='<path class="activeFace" fill-rule="evenodd" d="'+
      (exterior?'M0,0H584V294H0Z'+outlines[0]+outlines[1]:outlines[face])+'"/>';
    const arcs=ends.map(([a,b],e)=>{
      const mult=sides[e].filter(i=>i===face).length;
      const path=e===8?outlines[1]:'M'+points[a]+(e===4?'Q325,211 ':e===5?'Q240,193 ':'L')+points[b];
      return '<g data-edge="'+e+'" data-count="'+mult+'" class="'+(e===current?"now":mult?"on":"off")+
        '"><path d="'+path+'"/>'+tx(labels[e],edge(e)+(mult===2?" ×2":""),"edgeName")+'</g>';
    }).join("");
    const verts=points.map(([a,b],i)=>'<circle cx="'+a+'" cy="'+b+'" r="'+(i===dest?7:5)+
      '" class="'+(i===dest?'arrived':'')+'"/>'+tx(names[i],x(i),"vertexName")).join("");
    $("facePlot").innerHTML='<svg viewBox="0 0 584 294" role="img" aria-label="图 3.3　'+f(face)+'">'+
      shade+arcs+verts+fpos.map((p,i)=>tx(p,f(i),i===face?"chosen":"other")).join("")+'</svg>';
    $("faceSum").innerHTML='<span>'+(exterior?'外部面':'内部面')+'　d('+f(face)+') = '+len+'</span>'+
      '<span>面度和　'+degrees.map((n,i)=>i===face?'<b>'+n+'</b>':n).join(' + ')+' = '+2*ends.length+'</span>';
    let j=0;
    $("faceWalks").innerHTML='<div><strong>边界上的闭链</strong><span>'+(current===undefined?
      'φ = '+degrees.length:(step+1)+' / '+len+'　'+x(steps[step][1])+' → '+x(dest))+'</span></div>'+
      routes.map(([start,es])=>'<p><b>'+x(start)+'</b>'+es.map(([e,v])=>{
        const k=j++;
        return '<button data-step="'+k+'" aria-pressed="'+(step===k)+'"><i>'+edge(e)+'</i> '+x(v)+'</button>';
      }).join("")+'</p>').join("");
    $("faceWalks").querySelectorAll("button").forEach(b=>b.onclick=()=>{
      step=+b.dataset.step;draw();
      $("faceWalks").querySelector('[data-step="'+step+'"]').focus({preventScroll:true});
    });
    $("facePrev").disabled=step<=0;
    $("faceNext").disabled=step===len-1;
    $("faceAll").disabled=step<0;
  }
  $("facePrev").onclick=()=>{--step;draw();};
  $("faceNext").onclick=()=>{++step;draw();};
  $("faceAll").onclick=()=>choose(face);
  draw();
}
function circuitPanel(){
  return '<figure class="viz" id="circuitPanel"><div class="vizBar">'+
    '<button data-basis="book">正文支撑树</button><button data-basis="exercise">习题支撑树</button>'+
    '<button id="circuitReset">恢复原值</button></div><div id="circuitWork"><div id="circuitPlot"></div>'+
    '<div><div class="vizBar"><button data-channel="0">网络 N</button><button data-channel="1">网络 N′</button></div>'+
    '<div id="circuitSliders"></div></div></div><div id="circuitResults" aria-live="polite"></div>'+
    '<figcaption>粗边组成支撑树。调节余树上的电流和支撑树上的电压，查看五条支路的取值。切换支撑树时，各支路的电流与电压保持不变。'+
    '两个网络共用同一有向图。切换网络可分别调节各自的电流和电压。</figcaption></figure>';
}
function initCircuit(id){
  const g=db.circuit, panel=$("circuitPanel");
  const coords=[[22,201],[198,201],[374,201],[198,23]];
  const tags=[[105,228],[291,228],[72,80],[198,103],[324,80]];
  const name=(s,i)=>s+"₁₂₃₄₅"[i], num=x=>String(x).replace("-","−");
  const dot=(a,b)=>a.reduce((r,x,i)=>r+x*b[i],0);
  const expand=(mat,vals)=>g.edges.map((_,e)=>dot(mat.map(row=>row[e]),vals));
  const solution=(i,u)=>({w:expand(g.book.C,i),u:expand(g.book.B,u)});
  let pair,key,active;
  function reset(){
    pair=[solution([2,3],[1,4,-2]),solution([-1,2],[-3,2,1])];
    key=id==="problem-2.6.1"?"exercise":"book";
    active=0;
    controls();
  }
  function controls(){
    const d=g[key], state=pair[active];
    panel.querySelectorAll("[data-basis]").forEach(b=>b.setAttribute("aria-pressed",b.dataset.basis===key));
    panel.querySelectorAll("[data-channel]").forEach(b=>b.setAttribute("aria-pressed",+b.dataset.channel===active));
    function variable(s,i){
      const val=state[s][i],lim=Math.max(9,Math.abs(val));
      return '<label class="'+s+'"><b>'+name(s,i)+'</b><input type="range" min="'+(-lim)+'" max="'+lim+'" value="'+val+
        '" data-branch="'+i+'" data-quantity="'+s+'"><output>'+num(val)+'</output></label>';
    }
    $("circuitSliders").innerHTML=d.extra.map(e=>variable("w",e)).join("")+d.tree.map(e=>variable("u",e)).join("");
    $("circuitSliders").oninput=e=>{
      const slider=e.target, s=slider.dataset.quantity;
      const v=state[s].slice();
      v[+slider.dataset.branch]=slider.valueAsNumber;
      state[s]=s==="w"?expand(d.C,d.extra.map(i=>v[i])):expand(d.B,d.tree.map(i=>v[i]));
      slider.nextElementSibling.textContent=num(slider.valueAsNumber);
      draw();
    };
    draw();
  }
  function draw(){
    const d=g[key],{w,u}=pair[active];
    const edges=g.edges.map(([a,b],i)=>{
      const [x,y]=coords[a],[X,Y]=coords[b],dx=X-x,dy=Y-y;
      return '<g class="'+(d.tree.includes(i)?'inTree':'outside')+'"><path d="M'+x+' '+y+'L'+X+' '+Y+'"/>'+
        '<polygon points="-9,-7 8,0 -9,7" transform="translate('+(x+dx*.77)+' '+(y+dy*.77)+') rotate('+
        Math.atan2(dy,dx)*180/Math.PI+')"/></g>';
    });
    const nodes=coords.map(([x,y],i)=>'<g transform="translate('+x+' '+y+')"><circle r="16"/><text>'+i+'</text></g>');
    const labels=tags.map(([x,y],i)=>'<g transform="translate('+x+' '+y+')" data-wire="'+i+'" data-w="'+w[i]+'" data-u="'+u[i]+
      '"><rect x="-48" y="-22" width="96" height="46" rx="8"/><text y="-9">'+name("e",i)+'</text><text y="11" style="font-size:'+Math.min(17,145/(num(w[i]).length+num(u[i]).length+5))+'px">'+
      '<tspan class="w">w '+num(w[i])+'</tspan> <tspan class="u">u '+num(u[i])+'</tspan></text></g>');
    $("circuitPlot").innerHTML='<svg viewBox="0 0 396 258" role="img" aria-label="图 2.32">'+
      [...edges,...nodes,...labels].join("")+'</svg>';
    function row(label,xs){
      return '<div><b>'+label+'</b><span>('+xs.map(num).join(", ")+')ᵀ</span></div>';
    }
    function cross(label,x,y){
      const terms=x.map((v,i)=>v*y[i]);
      const expr=terms.map((v,i)=>(i&&v>=0?"+":"")+num(v)).join(" ");
      return '<div><b>'+label+'</b><span>'+expr+' = <strong>'+num(dot(x,y))+'</strong></span></div>';
    }
    $("circuitResults").innerHTML=row("w",w)+row("u",u)+
      row("B<sub>F</sub> w",d.B.map(r=>dot(r,w)))+row("C<sub>F</sub> u",d.C.map(r=>dot(r,u)))+
      cross("uᵀw′",pair[0].u,pair[1].w)+cross("wᵀu′",pair[0].w,pair[1].u);
  }
  panel.querySelectorAll("[data-basis]").forEach(b=>b.onclick=()=>{key=b.dataset.basis;controls();});
  panel.querySelectorAll("[data-channel]").forEach(b=>b.onclick=()=>{active=+b.dataset.channel;controls();});
  $("circuitReset").onclick=reset;
  reset();
}
const routeModes={"text-2.5-figure223":"tree","ex-2.5.1":"example","def-2.5-p115-1":"example",
  "thm-2.5":"example","text-2.5-s3":"example","text-2.5-figure228":"matrix","def-2.5-p119-1":"matrix",
  "text-2.5-diameter":"matrix","problem-2.5.3":"grid","problem-2.5.4":"inward","problem-2.5.5":"fares"};
function routePanel(){
  return '<figure id="routePanel" class="viz"><div class="vizBar" id="routeControls"></div>'+
    '<div id="routeWork"><div id="routePlot"></div><div id="routeTable"></div></div>'+
    '<div id="routeLabels"></div><div id="routeResult" aria-live="polite"></div>'+
    '<div class="vizBar" id="routeSteps"></div><figcaption id="routeCaption"></figcaption></figure>';
}
function routeSVG(data,key,selected,path,seen,name){
  const grid=key==="grid",tree=key==="tree";
  const coords=tree?mstPlots.book:grid?
    [[27,153],[150,30],[150,153],[150,276],[273,30],[273,153],[273,276],[396,30],[396,153],[396,276],[519,153]]:
    key==="matrix"?[[34,157],[159,267],[370,157],[159,50],[370,267],[370,50]]:
    [[30,153],[155,32],[155,274],[365,32],[365,153],[365,274]];
  const edges=[],labels=[],rank=e=>path.includes(e)?2:selected.includes(e)?1:0;
  const order=[...data.edges.keys()].filter(i=>!tree||i%2===0).sort((i,j)=>rank(i)-rank(j));
  for(const i of order){
    const [u,v]=data.edges[i],[x,y]=coords[u],[a,b]=coords[v],dx=a-x,dy=b-y;
    const bend=key==="matrix"&&data.edges.some(([i,j])=>i===v&&j===u)?40:0;
    const l=Math.hypot(dx,dy),mx=(x+a)/2+dy/l*bend,my=(y+b)/2-dx/l*bend;
    const point=t=>[(1-t)**2*x+2*t*(1-t)*mx+t*t*a,(1-t)**2*y+2*t*(1-t)*my+t*t*b];
    const theta=l>210?.83:.72,[ax,ay]=point(theta),[bx,by]=point(theta-.015);
    const angle=Math.atan2(ay-by,ax-bx)*180/Math.PI;
    const [tx,ty]=point(tree?({4:.68,16:.68,20:.78,22:.78}[i]??.5):grid?.42:.40);
    const cls=["faint","chosen","route"][rank(i)];
    edges.push('<g class="'+cls+'" data-route-edge="'+i+'"><title>'+name(u)+(tree?' − ':' → ')+name(v)+
      '　边权 '+data.costs[i]+'</title><path d="M'+x+' '+y+'Q'+mx+' '+my+' '+a+' '+b+'"/>'+
      (tree?'':'<polygon points="-8,-6 7,0 -8,6" transform="translate('+ax+' '+ay+') rotate('+angle+')"/>')+'</g>');
    labels.push('<g class="'+cls+'" transform="translate('+tx+' '+ty+')"><rect x="-13" y="-12" width="26" height="24" rx="5"/>'+
      '<text>'+data.costs[i]+'</text></g>');
  }
  const nodes=coords.map(([x,y],v)=>'<g class="'+(seen.has(v)?'fixed':'fresh')+'" transform="translate('+x+' '+y+')">'+
    '<circle r="'+(grid?20:18)+'"/><text>'+name(v)+'</text></g>');
  return '<svg role="img" aria-label="路线" viewBox="0 0 '+(grid?546:400)+' 306">'+[...edges,...labels,...nodes].join("")+'</svg>';
}
function initRoute(mode,id){
  const backward=mode==="inward",key=backward?"grid":mode,fares=key==="fares",data=db.paths[key];
  const table=fares||key==="matrix",tree=key==="tree",example=key==="example";
  const name=v=>key==="grid"&&v===10?"y₀":(example&&v>0?"y":"x")+"₀₁₂₃₄₅₆₇₈₉"[fares?v+1:v];
  const n=data.runs[0].labels.length,vs=Array.from({length:n},(_,j)=>j);
  let r=0,v=tree?5:key==="grid"?10:1,step=n-1,choice=0;
  if(key==="matrix"){r=id==="text-2.5-diameter"?5:1;v=r===5?1:4;}
  if(example){step=id==="text-2.5-s3"?3:1;v=data.edges[data.runs[0].steps[step-1]][1];}
  const menu=(id,label,options)=>'<select id="'+id+'" aria-label="'+label+'">'+options.map((s,i)=>
    '<option value="'+i+'">'+s+'</option>').join("")+'</select>';
  $("routePanel").classList.add(mode);
  $("routeControls").innerHTML=tree?menu("routeMode","路线",["最小树中的路","原图中的最短路"]):
    backward?menu("routeMode","根",["根 x₀","根 x₁ · 最小权内向树","根 x₁ · 最短路内向树"]):
    (table?menu("routeFrom","起点",vs.map(i=>"起点 "+name(i))):'<b>起点 '+name(0)+'</b>')+
      menu("routeTo","终点",vs.map(i=>"终点 "+name(i)));
  $("routeCaption").textContent=fares?"按行选起点，按列选终点。":(table?"选取表中任一项，查看相应的最短路。":"")+
    (tree?"棕色标出选定的路线。":"粗线表示树中的弧，棕色标出选定的路线。");
  if(backward)$("routeCaption").textContent="粗线表示树中的弧。";
  function draw(){
    const run=data.runs[r],original=tree&&!choice;
    const selected=backward?[[],db.paths.incoming,db.paths.toward][choice]:
      original?db.mst.book.runs[0].prim[0].steps.map(i=>i*2):run.steps.slice(0,step);
    const seen=new Set(backward?(choice?vs:[0]):[r,...selected.map(i=>data.edges[i][1])]);
    let path=[];
    if(!backward){
      for(let x=v;x!==r;){
        const e=selected.find(i=>data.edges[i][1]===x);
        if(e===undefined||path.length>=n)throw Error("Invalid path data");
        path.unshift(e);x=data.edges[e][0];
      }
      if(!tree)$("routeTo").value=v;
    }
    const labels=run.labels[step];
    if(!fares)$("routePlot").innerHTML=routeSVG(data,key,selected,path,seen,name);
    if(table){
      $("routeFrom").value=r;
      $("routeTable").innerHTML='<table><thead><tr><th>↘</th>'+vs.map(name).map(s=>'<th scope="col">'+s+'</th>').join("")+
        '</tr></thead><tbody>'+data.runs.map((row,i)=>'<tr><th scope="row">'+name(i)+'</th>'+
          row.labels.at(-1).map((val,j)=>'<td><button data-route-pair="'+i+','+j+'" aria-label="'+name(i)+' → '+name(j)+'　'+val+
          '" aria-pressed="'+(r===i&&v===j)+'">'+val+'</button></td>').join("")+'</tr>').join("")+'</tbody></table>';
      $("routeTable").querySelectorAll("button").forEach(b=>b.onclick=()=>{
        [r,v]=b.dataset.routePair.split(",").map(Number);draw();
        $("routeTable").querySelector('[aria-pressed=true]').focus({preventScroll:true});
      });
    }
    if(example||mode==="grid"){
      $("routeLabels").innerHTML='<small>顶点标号</small>'+vs.map(i=>'<span class="'+(seen.has(i)?'fixed':'')+'">'+
        name(i)+' <b>'+(labels[i]??'∞')+'</b></span>').join("");
    }
    const sum=es=>es.reduce((s,i)=>s+data.costs[i],0);
    if(backward)$("routeResult").innerHTML=choice?'总权　<strong>'+sum(selected)+'</strong>':index.get(id).note.split("。")[0]+'。';
    else{
      const direct=data.edges.findIndex(([a,b])=>a===r&&b===v);
      const route=[r,...path.map(i=>data.edges[i][1])].map(name).join(' → ');
      const tariff=fares&&r!==v?'<small>'+(direct<0?'无直达航线':'直达票价 '+data.costs[direct])+'</small>':'';
      const num=path.length>1?path.map(i=>data.costs[i]).join(' + ')+' = ':'';
      $("routeResult").innerHTML='<b>'+route+'</b><span>'+(fares?"最低票价":original?"权和":"距离")+'　'+num+
        '<strong>'+sum(path)+'</strong></span>'+tariff;
    }
    if(example){
      $("routeSteps").innerHTML=vs.map(i=>'<button data-route-step="'+i+'" aria-pressed="'+(i===step)+'">'+
        (i?'第 '+i+' 步':'初始')+'</button>').join("");
      $("routeSteps").querySelectorAll("button").forEach(b=>b.onclick=()=>{
        step=+b.dataset.routeStep;v=step?data.edges[run.steps[step-1]][1]:r;draw();
        $("routeSteps").children[step].focus({preventScroll:true});
      });
    }
  }
  if(tree||backward)$("routeMode").onchange=e=>{choice=+e.target.value;draw();};
  else $("routeTo").onchange=e=>{v=+e.target.value;step=n-1;draw();};
  if(table)$("routeFrom").onchange=e=>{r=+e.target.value;draw();};
  draw();
}
const puzzleModes={"ex-2.5.2":0,"text-2.5-figure229":0,"text-2.5-figure230":1,"problem-2.5.6":2,"problem-2.5.2":4};
function puzzlePanel(){
  return '<figure id="puzzlePanel" class="viz"><div class="vizBar" id="puzzleChoice"></div>'+
    '<div id="puzzlePlot"></div><div id="puzzleInfo" aria-live="polite"></div><div id="puzzleWay"></div>'+
    '<div id="puzzlePlay" class="vizBar"><button id="puzzleBack">上一步</button><span id="puzzleAt"></span>'+
    '<button id="puzzleNext">下一步</button><button id="puzzleReset">重来</button></div>'+
    '<div class="vizBar" id="puzzleMoves"></div><figcaption id="puzzleCaption"></figcaption></figure>';
}
function initPuzzle(mode){
  const river=mode===4,source=river?db.puzzles.river:db.puzzles.water;
  const choices=river?["第 3 次 · 狼","第 3 次 · 卷心菜"]:source.map(d=>d.caps.join("、")+" 升");
  let id=river?0:mode,history=[],step=0,manual=false;
  const option=$("puzzleChoice");
  option.innerHTML='<select id="puzzleSet" aria-label="'+(river?'路线':'选择桶的容量')+'">'+
    choices.map((c,i)=>'<option value="'+i+'">'+c+'</option>').join("")+'</select>';
  $("puzzleSet").value=id;
  const names=["摆渡人","狼","山羊","卷心菜"];
  const waterLabel=(from,to)=>{
    const i=from.findIndex((v,j)=>v>to[j]),j=from.findIndex((v,j)=>v<to[j]);
    return "ABC"[i]+" → "+"ABC"[j]+"　"+(from[i]-to[i])+" 升";
  };
  function reset(){
    const d=source[id];
    step=0;manual=!river&&!d.solution.length;
    history=river?d:[d.states[0].levels,...d.solution];
    draw();
  }
  function draw(){
    const now=history[step],prev=history[step-1],d=source[id],moves=$("puzzleMoves");
    $("puzzlePlay").classList.toggle("manual",manual);
    $("puzzleBack").disabled=step===0;
    $("puzzleBack").textContent=manual?"撤销":"上一步";
    $("puzzleNext").hidden=manual;
    $("puzzleNext").disabled=step===history.length-1;
    $("puzzleAt").textContent=manual?"已倒 "+step+" 次":step+" / "+(history.length-1);
    $("puzzleWay").textContent=step?"":"初始";
    if(river){
      const bank=side=>'<section><b>'+(side?'对岸':'出发岸')+'</b><div>'+
        names.map((s,i)=>'<span class="'+(i?'cargo':'boatman')+'">'+(now[i]===side?s:'')+'</span>').join("")+'</div></section>';
      const boat='<svg viewBox="0 0 80 62" aria-hidden="true"><path d="M6 37h68l-13 15H18Z" fill="currentColor"/>'+
        '<path d="M39 37V5L13 30H39" fill="none" stroke="currentColor" stroke-width="4"/></svg>';
      $("puzzlePlot").innerHTML='<div class="banks">'+bank(false)+'<div class="river '+(now[0]?'arrived':'')+'">'+boat+'</div>'+bank(true)+'</div>';
      $("puzzleInfo").textContent="已过河次数　"+step;
      if(step){
        const cargo=names.slice(1).find((_,i)=>prev[i+1]!==now[i+1]);
        $("puzzleWay").textContent=cargo?cargo+"　"+(now[0]?"→ 对岸":"← 出发岸"):"独自返回";
      }
      return;
    }
    const state=d.states.find(s=>s.levels.join()===now.join());
    const split=now.filter(n=>n*2===d.caps[0]).length===2;
    const jug=(cap,j)=>{
      const h=cap*11,level=now[j]*11;
      return '<g transform="translate('+(j*111+15)+' 0)">'+
        '<text x="47" y="19">'+"ABC"[j]+' · '+cap+' 升</text>'+
        '<rect class="water" x="3" width="88" height="'+level+'" y="'+(170-level)+'" rx="3"/>'+
        '<path d="M2 '+(170-h)+'V165Q2 171 8 171H86Q92 171 92 165V'+(170-h)+'"/>'+
        Array.from({length:cap-1},(_,i)=>'<path class="tick" d="M3 '+(159-i*11)+'h9"/>').join("")+
        '<text class="amount" x="47" y="196">'+now[j]+' 升</text></g>';
    };
    $("puzzlePlot").innerHTML='<svg id="jugPlot" viewBox="0 0 346 212" role="img" aria-label="'+
      now.join("、")+' 升">'+d.caps.map(jug).join("")+'</svg>';
    $("puzzleInfo").innerHTML='<span>可达状态　<b>'+d.states.length+'</b></span><span>'+
      (split?"已平分":d.solution.length?"最少倾倒次数　<b>"+d.solution.length+"</b>":"无法平分")+'</span>';
    if(step)$("puzzleWay").textContent=waterLabel(prev,now);
    moves.innerHTML=state.next.map((to,j)=>'<button data-pour="'+j+'">'+waterLabel(now,to)+'</button>').join("")+
      (manual&&d.solution.length?'<button id="puzzleDemo">按最短方案演示</button>':'');
    moves.querySelectorAll('[data-pour]').forEach(b=>b.onclick=()=>{
      manual=true;history=history.slice(0,step+1);history.push(state.next[+b.dataset.pour]);step++;draw();
    });
    if($("puzzleDemo"))$("puzzleDemo").onclick=reset;
    $("puzzleCaption").textContent="每次倒到一桶空或另一桶满。选择倾倒方向，可自行尝试。";
  }
  $("puzzleSet").onchange=e=>{id=+e.target.value;reset();};
  $("puzzleBack").onclick=()=>{step--;draw();};
  $("puzzleNext").onclick=()=>{step++;draw();};
  $("puzzleReset").onclick=reset;
  reset();
}
const countModes = {"ex-2.3":"six","text-2.3-figure218":"four"};
function countPanel(mode){
  const table=mode==="four",d=db.counts[mode];
  const filters=table?
    '<div class="countGroup" aria-label="支撑树编号">'+d.group.map((g,i)=>
      '<button data-count-pick="'+i+'" aria-label="第 '+(i+1)+' 棵，同构类 '+(g+1)+'">'+(i+1)+
        '<small>'+["Ⅰ","Ⅱ","Ⅲ","Ⅳ","Ⅴ","Ⅵ","Ⅶ","Ⅷ"][g]+'</small></button>').join("")+'</div>':
    '<div class="countOptions"><span>按弧筛选</span><div class="countFilters">'+
      [-1,...d.edges.keys()].map(i=>'<button data-count-filter="'+i+'">'+(i<0?"全部":countArc(i))+'</button>').join("")+
      '</div><span>支撑树的弧集</span><strong id="countSet"></strong><button id="countReset">教材中的支撑树</button></div>';
  return '<figure id="countPanel" class="'+mode+'"><div class="countBar">'+
    '<button id="countPrev">上一棵</button><select id="countSelect" aria-label="支撑树编号"></select>'+
    '<button id="countNext">下一棵</button></div><div class="countWork">'+
    '<div id="countPlot"></div>'+filters+'</div><div id="countInfo" aria-live="polite"></div>'+
    '<figcaption>'+(table?'图 2.18 中的支撑树按从左到右、从上到下的顺序编号。同色顶点相互对应。点选一棵树，查看它与本类代表之间的同构。':
      '粗线标出支撑树，箭头保留原图的弧向。选择一条弧，查看所有含这条弧的支撑树。')+'</figcaption></figure>';
}
const countArc = i => "a"+"₁₂₃₄₅₆₇₈₉"[i];
function initCounts(mode){
  const four=mode==="four",d=db.counts[mode],select=$("countSelect");
  const vertices=four?[[118,22],[118,117],[24,200],[212,200]]:
    [[180,26],[35,132],[86,302],[180,186],[325,132],[274,302]];
  const order=d.trees.map((_,i)=>i);
  if(!four)order.reverse();
  const sub=i=>"x"+"₁₂₃₄₅₆"[i];
  const number=i=>four?i+1:d.trees.length-i;
  let list=order,at=0,filter=-1;
  function plot(i,name,rename){
    const active=d.trees[i], coords=vertices;
    const paths=d.edges.map(([u,v],e)=>{
      const selected=active.includes(e);
      if(four&&!selected)return "";
      const [x,y]=coords[u],[a,b]=coords[v],dx=a-x,dy=b-y;
      const angle=Math.atan2(dy,dx)*180/Math.PI,k=four?.62:.75;
      const label=four?"":'<g transform="translate('+(x+dx*.43)+' '+(y+dy*.43)+')">'+
        '<rect x="-15" y="-12" width="30" height="24" rx="5"/><text>'+countArc(e)+'</text></g>';
      return '<g data-count-arc="'+e+'" class="'+(selected?"chosen":"unused")+(e===filter?" required":"")+'">'+
        '<title>'+sub(u)+' → '+sub(v)+'</title><path d="M'+x+' '+y+'L'+a+' '+b+'"/>'+
        '<polygon points="-8,-6 7,0 -8,6" transform="translate('+(x+dx*k)+' '+(y+dy*k)+') rotate('+angle+')"/>'+label+'</g>';
    }).join("");
    const nodes=coords.map(([x,y],v)=>
      '<g class="point" data-color="'+(four?(rename?rename[v]:v):"plain")+'" transform="translate('+x+' '+y+')">'+
      '<circle r="'+(four?18:17)+'"/><text>'+sub(v)+'</text></g>').join("");
    return '<div><svg role="img" aria-label="'+name+'" viewBox="0 0 '+(four?'236 224':'360 332')+'">'+
      paths+nodes+'</svg>'+(four?'<b>'+name+'</b>':'')+'</div>';
  }
  function draw(){
    const i=list[at],active=d.trees[i];
    select.value=String(i);
    if(four){
      const g=d.group[i],rep=d.representatives[g],rename=d.rename[i];
      $("countPlot").innerHTML=plot(i,"所选的树 · "+number(i),rename)+plot(rep,"本类代表 · "+number(rep));
      $("countInfo").innerHTML='<div><b>同构类 '+(g+1)+'</b>　同类的支撑树　'+
        order.filter(j=>d.group[j]===g).map(number).join("、")+'</div><div>顶点对应　'+
        rename.map((v,j)=>'<span>'+sub(j)+' → '+sub(v)+'</span>').join(' ')+'</div>';
      $("countPanel").querySelectorAll("[data-count-pick]").forEach(b=>{
        const j=Number(b.dataset.countPick);
        b.setAttribute("aria-pressed",i===j);
        b.classList.toggle("peer",g===d.group[j]);
      });
    }else{
      $("countPlot").innerHTML=plot(i,"图 2.17 的支撑树 "+number(i));
      $("countSet").textContent="{"+active.map(countArc).join(", ")+"}";
      $("countInfo").textContent=(filter<0?"全部":"含 "+countArc(filter))+" · "+list.length+" 棵　"+
        (at+1)+" / "+list.length;
      $("countPanel").querySelectorAll("[data-count-filter]").forEach(b=>
        b.setAttribute("aria-pressed",Number(b.dataset.countFilter)===filter));
    }
  }
  function choose(k){
    filter=k;
    list=order.filter(i=>k<0||d.trees[i].includes(k));
    at=0;
    select.innerHTML=list.map(i=>'<option value="'+i+'">第 '+number(i)+' 棵</option>').join("");
    draw();
  }
  $("countPanel").querySelectorAll("[data-count-pick]").forEach(b=>b.onclick=()=>{at=+b.dataset.countPick;draw();});
  $("countPanel").querySelectorAll("[data-count-filter]").forEach(b=>b.onclick=()=>choose(+b.dataset.countFilter));
  if(!four)$("countReset").onclick=()=>choose(-1);
  select.onchange=()=>{at=list.indexOf(+select.value);draw();};
  $("countPrev").onclick=()=>{at=(at+list.length-1)%list.length;draw();};
  $("countNext").onclick=()=>{at=(at+1)%list.length;draw();};
  choose(-1);
}
const vectorModes = {
  "text-2.2-figure29":"C", "text-2.2-figure210":"C", "text-2.2-figure211":"B",
  "text-2.2-figure213":"B", "text-2.2-figure216":"BC", "thm-2.2.6":"BC",
  "eq-2.2.8":"B", "eq-2.2.9":"B", "eq-2.2.10":"B", "eq-2.2.11":"B", "eq-2.2.12":"B",
  "eq-2.2.13":"C", "eq-2.2.14":"C", "eq-2.2.15":"C", "eq-2.2.16":"C", "eq-2.2.17":"C",
  "problem-2.2.3":"B", "problem-2.2.5":"B"
};
function vectorPanel(){
  return '<figure id="vectorPanel"><figcaption><div>'+
    '<button data-space="B">割空间</button><button data-space="C">圈空间</button>'+
    '<button data-space="BC">边空间</button></div><button id="vectorReset">恢复原值</button></figcaption>'+
    '<div class="vectorWork"><div id="vectorPlot"></div><div class="vectorSide"><strong id="vectorLabel"></strong>'+
    '<div id="vectorTuple" aria-live="polite"></div><p>选一行，查看相应的基本键或基本圈。边旁标明弧的编号和这一行的取值。</p>'+
    '<p>支撑树的边用粗线表示。箭头表示原图的弧向，正负号表示相应的向量分量。</p></div></div>'+
    '<div id="vectorGrid" tabindex="0"></div><div class="vectorHelp">'+
    '修改系数可重新计算线性组合。教材给出的系数和计算结果已经 Lean 核验，修改后的数值由浏览器计算。</div></figure>';
}
function initVectors(id){
  const exercise=id==="problem-2.2.3", d=db.vectors[exercise?"exercise":"book"];
  const vertices=exercise?[[196,18],[43,101],[349,101],[196,185],[43,269],[196,352],[349,269]]:
    [[192,20],[39,128],[345,128],[192,184],[99,313],[285,313]];
  const sub=n=>String(n).replace(/[0-9]/g,i=>"₀₁₂₃₄₅₆₇₈₉"[i]);
  const label=i=>"a"+sub(i+1);
  const value=x=>String(x).replace("-","−");
  const records=[...d.B,...d.C].map((row,i)=>{
    const cut=i<d.tree.length,j=cut?i:i-d.tree.length;
    const e=cut?d.tree[j]:d.extra[j];
    return {row,e,key:cut?"B":"C",name:(cut?"g":"f")+sub(e+1),
      coefficient:cut?d.cut[j]:d.cycle[j]/d.cycleScale};
  });
  let mode=vectorModes[id], selected=id==="text-2.2-figure210"?7:-1;
  let rows,coefficients;
  function plot(vector){
    const lines=d.edges.map(([u,v],i)=>{
      const [x,y]=vertices[u],[a,b]=vertices[v],dx=a-x,dy=b-y;
      const mx=x+dx*.78,my=y+dy*.78,angle=Math.atan2(dy,dx)*180/Math.PI;
      const bit=vector[i],txt=label(i)+" "+(bit>0?"+":"")+value(bit),width=txt.length*10+4;
      const style=(d.tree.includes(i)?"tree ":"")+(bit===0?"zero":bit>0?"pos":"neg");
      return '<g class="'+style+'" data-arc="'+i+'" data-value="'+bit+'">'+
        '<path d="M'+x+" "+y+"L"+a+" "+b+'"/>'+
        '<polygon points="-8,-6 7,0 -8,6" transform="translate('+(mx)+" "+(my)+') rotate('+angle+')"/>'+
        '<g transform="translate('+(x+dx*.43)+' '+(y+dy*.43)+')"><rect x="'+(-width/2)+'" y="-12" width="'+width+'" height="24" rx="5"/>'+
        '<text>'+txt+'</text></g></g>';
    }).join("");
    const dots=vertices.map(([x,y])=>'<circle r="7" cx="'+x+'" cy="'+y+'"/>').join("");
    $("vectorPlot").innerHTML='<svg viewBox="0 0 390 '+(exercise?372:340)+'" role="img" aria-labelledby="vectorLabel vectorTuple">'+lines+dots+'</svg>';
  }
  function update(){
    const result=d.edges.map((_,i)=>rows.reduce((total,r,k)=>total+r.row[i]*coefficients[k],0));
    const selectedRow=rows.find(r=>r.e===selected);
    const vector=selectedRow?selectedRow.row:result;
    $("vectorLabel").textContent=selectedRow?
      (selectedRow.key==="B"?"基本割向量 ":"基本圈向量 ")+selectedRow.name:"线性组合"+(mode==="B"?" g":mode==="C"?" f":"");
    $("vectorTuple").textContent="("+vector.map(value).join(", ")+")";
    $("vectorGrid").querySelectorAll("[data-pivot]").forEach(b=>{
      const active=+b.dataset.pivot===selected;
      b.setAttribute("aria-pressed",active);
      b.closest("tr").classList.toggle("active",active);
    });
    $("vectorGrid").querySelectorAll("tfoot td").forEach((cell,i)=>cell.textContent=value(result[i]));
    plot(vector);
  }
  function build(){
    rows=records.filter(r=>mode.includes(r.key));
    coefficients=rows.map(r=>r.coefficient);
    $("vectorPanel").querySelectorAll("[data-space]").forEach(b=>b.setAttribute("aria-pressed",b.dataset.space===mode));
    const cells=d.edges.map((_,i)=>'<th scope="col">'+label(i)+'</th>').join("");
    const body=rows.map(({name,row,e,coefficient})=>
      '<tr><th scope="row"><button data-pivot="'+e+'">'+name+'</button></th>'+
      '<td><input type="number" min="-999" max="999" step="0.5" required aria-label="'+name+' 的系数" value="'+coefficient+'"></td>'+
      row.map((x,i)=>'<td class="'+(i===e?"pivot":x===0?"zero":"")+'">'+value(x)+'</td>').join("")+'</tr>').join("");
    $("vectorGrid").innerHTML='<table><thead><tr><th>基向量</th><th>系数</th>'+cells+'</tr></thead><tbody>'+body+
      '</tbody><tfoot><tr><th colspan="2"><button data-pivot="-1">线性组合</button></th>'+
      '<td></td>'.repeat(d.edges.length)+'</tr></tfoot></table>';
    update();
    $("vectorGrid").onclick=e=>{
      const b=e.target.closest("[data-pivot]");
      if(b){selected=+b.dataset.pivot;update();}
    };
    $("vectorGrid").querySelectorAll("input").forEach((el,k)=>{
      el.oninput=()=>{
        if(!el.validity.valid)return;
        coefficients[k]=el.valueAsNumber;selected=-1;update();
      };
      el.onchange=()=>{if(!el.validity.valid)el.value=coefficients[k];};
      el.onblur=el.onchange;
    });
  }
  $("vectorPanel").querySelectorAll("[data-space]").forEach(b=>b.onclick=()=>{
    if(mode!==b.dataset.space){mode=b.dataset.space;selected=-1;build();}
  });
  $("vectorReset").onclick=()=>{selected=-1;build();};
  build();
}
const treeModes = {
  "text-2.1-figure25":1, "thm-2.1.6":1, "cor-2.1.6":1,
  "thm-2.1.7":0, "cor-2.1.7":0, "problem-2.1.14":1,
  "def-2.1-p88-2":1, "def-2.1-p88-5":0
};
const treeLabel = i => "a"+"₁₂₃₄₅₆₇₈₉"[i];
function treePanel(){
  const group = (tree, label) => '<div class="treeChoice"><span>'+label+'</span><div>'+
    db.figure25.map((e,i)=>e.tree===tree?'<button data-tree-edge="'+i+'">'+treeLabel(i)+'</button>':"").join("")+
    '</div></div>';
  return '<figure id="treePanel"><div id="treePlot"></div><div class="treeOptions">'+
    '<figcaption>图 2.5　支撑树与余树</figcaption>'+
    group(false,"加到支撑树中的边")+group(true,"加到余树中的边")+
    '<div id="treeResult" aria-live="polite"></div></div></figure>';
}
function initTree(first){
  const vertices=[[132,22],[26,136],[132,172],[224,98],[244,180],[132,285]];
  const labels=[[62,66],[193,48],[163,122],[254,131],[151,230],[190,193],[209,250],[57,230],[71,134]];
  function show(pick){
    const {tree, marked}=db.figure25[pick];
    const active=new Set(marked);
    $("treeResult").innerHTML='<span>'+(tree?"键的边集":"圈的边集")+'</span><strong>{'+
      marked.map(treeLabel).join(", ")+'}</strong>';
    $("treePanel").querySelectorAll("button").forEach(b=>{
      b.setAttribute("aria-pressed",+b.dataset.treeEdge===pick);
    });
    const paths=db.figure25.map(({ends:[a,b],tree:inTree},i)=>{
      const [x,y]=vertices[a], [u,v]=vertices[b], [lx,ly]=labels[i];
      const state=(inTree?"tree":"cotree")+(active.has(i)?" marked":"")+(pick===i?" chosen":"");
      return '<g data-line="'+i+'" class="'+state+'"><title>'+treeLabel(i)+' · '+(inTree?"支撑树 T":"余树")+'</title>'+
        '<path d="M'+x+' '+y+'L'+u+' '+v+'"/><text x="'+lx+'" y="'+ly+'">'+treeLabel(i)+'</text></g>';
    }).join("");
    const dots=vertices.map(([x,y])=>'<circle r="7" cx="'+x+'" cy="'+y+'"/>').join("");
    $("treePlot").innerHTML='<svg viewBox="0 0 280 307" role="img" aria-label="图 2.5　支撑树与余树">'+paths+dots+
      '</svg><div class="treeLegend"><span>支撑树 T</span><span>余树</span></div>';
    $("treePlot").querySelectorAll("[data-line]").forEach(g=>g.onclick=()=>show(+g.dataset.line));
  }
  $("treePanel").querySelectorAll("button").forEach(b=>b.onclick=()=>show(+b.dataset.treeEdge));
  show(first);
}
const matrixModes = {
  "def-1.9-p61-1": "adj", "text-1.9-adj":"adj", "def-1.9-p61-2":"base",
  "def-1.9-p62-1":"signed", "text-1.9-inc":"ends",
  "problem-1.9.1":"six", "problem-1.9.2":"six", "problem-1.9.3":"ends",
  "thm-1.9.2":"power", "eq-1.9.2":"power", "problem-1.9.7":"laplace",
  "problem-1.9.8":"roots",
};
function matrixPanel(){
  return '<figure id="matrixPanel"><div class="walkNames" id="matrixTabs"></div>'+
    '<div id="matrixControls"></div><div class="matrixPair">'+
    '<div id="matrixPlot"></div><div id="matrixGrid"></div></div>'+
    '<output aria-live="polite" id="matrixReading"></output><div id="matrixChain"></div>'+
    '<figcaption id="matrixHint"></figcaption></figure>';
}
function matrixDrawing(graph, directed, vs, es, nodes, chosen, key) {
  const big=graph.adj.length===6;
  const xy=key==="diamond"?[[160,225],[91,138],[229,138],[160,51],[25,138],[295,138]]:
    key==="triangles"?[[280,223],[160,223],[280,55],[160,55],[40,55],[40,223]]:
    big?[[160,28],[47,113],[80,242],[160,147],[273,113],[240,242]]:
    [[72,69],[256,69],[256,190],[72,190]];
  let svg='<svg role="img" aria-label="'+(directed?"D":"G")+'" viewBox="0 0 320 '+(big?280:238)+'"><defs>';
  for (const c of ["accent","warn"]) {
    svg+='<marker id="matrix-'+c+'" viewBox="0 0 9 8" refX="8" refY="4" markerWidth="9" markerHeight="8" orient="auto" markerUnits="userSpaceOnUse"><path d="M0,0 L9,4 L0,8 L2,4Z" fill="var(--'+c+')"/></marker>';
  }
  svg+='</defs>';
  const offsets=key==="diamond"?[[-12,9],[12,9],[-12,-6],[12,-6],[0,-14],[0,-14]]:
    key==="triangles"?[[0,16],[16,2],[12,8],[15,2],[-14,8],[0,16],[-16,2]]:
    big?[[-10,-9],[10,-9],[6,14],[14,3],[-12,-4],[12,-4],[0,16],[-13,5],[-6,14]]:
    [[0,-12],[0,17],[16,0],[0,15],[-16,0],[42,14],[-3,-8]];
  graph.edges.forEach(([u,v],i)=>{
    const [x,y]=xy[u], [X,Y]=xy[v], active=chosen.includes(i);
    const curve=big?0:i===0?-72:i===1?40:0;
    const a=(x+X)/2,b=(y+Y)/2+curve;
    const from=Math.hypot(a-x,b-y),to=Math.hypot(a-X,b-Y);
    const d=u===v?'M60,202 C-1,246 0,139 60,178':
      'M'+(x+17*(a-x)/from)+','+(y+17*(b-y)/from)+' Q'+a+','+b+' '+
      (X+18*(a-X)/to)+','+(Y+18*(b-Y)/to);
    const [dx,dy]=offsets[i];
    const arrow=directed?' marker-end="url(#matrix-'+(active?"warn":"accent")+')"':'';
    svg+='<g data-index="'+i+'" class="matrixEdge'+(active?' lit':'')+'"><path d="'+d+'"'+arrow+
      '/><text x="'+(u===v?19:a+dx)+'" y="'+(u===v?161:(y+Y)/2+curve/2+dy)+'">'+es[i]+'</text></g>';
  });
  xy.forEach(([x,y],i)=>{
    svg+='<g class="matrixNode'+(nodes.includes(i)?' lit':'')+'" transform="translate('+x+','+y+')">'+
      '<circle r="16"/><text y="5">'+vs[i]+'</text></g>';
  });
  return svg+'</svg>';
}
function matrixWalks(graph,k) {
  const paths=graph.adj.map(()=>graph.adj.map(()=>[]));
  function visit(start,v,steps){
    if(steps.length===k) { paths[start][v].push(steps); return; }
    graph.edges.forEach(([a,b],e)=>{ if(a===v) visit(start,b,steps.concat(e)); });
  }
  graph.adj.forEach((_,i)=>visit(i,i,[]));
  return paths;
}
function initMatrices(mode){
  const exercise=["six","laplace"].includes(mode), roots=mode==="roots", powers=mode==="power"||roots;
  const modes=roots?["diamond","triangles"]:exercise?["adj","base","signed","binary","laplace"]:["adj","base","signed","ends"];
  const labels=roots?["习题 1.9.8 左图","右图"]:exercise?["A(D)","A(G)","M(D)","M(G)","L(G)"]:["图 1.60","图 1.61","图 1.62","图 1.63"];
  const ticks="₁₂₃₄₅₆₇₈₉", sum=xs=>xs.reduce((a,b)=>a+b,0);
  const tabs=$("matrixTabs"), controls=$("matrixControls"), grid=$("matrixGrid");
  let key=roots?"diamond":mode==="six"?"adj":mode, k=2, row=0,col=1,choice=0,paths;
  let graph, A, directed, incidence, symbol, vs, es;
  if(!powers||roots) tabs.innerHTML=modes.map((m,i)=>'<button data-matrix="'+m+'">'+labels[i]+'</button>').join("");
  function showCell() {
    const values=paths?.[row][col], walk=values?.[choice];
    const endpoints=incidence?[row,...graph.edges[col]]:[row,col];
    const edges=paths?(walk||[]):incidence?[col]:graph.edges.flatMap(([a,b],e)=>
      (key==="laplace"&&row===col?(row===a||row===b):
        (row===a&&col===b)||(!directed&&row===b&&col===a))?[e]:[]);
    $("matrixPlot").innerHTML=matrixDrawing(graph,directed,vs,es,endpoints,edges,key);
    grid.querySelectorAll("[data-cell]").forEach(b=>{
      const [i,j]=b.dataset.cell.split(",").map(Number);
      b.classList.toggle("axis",i===row||j===col);
      b.setAttribute("aria-pressed",i===row&&j===col);
    });
    grid.querySelectorAll("th").forEach(t=>t.classList.toggle("marked",
      +t.dataset.row===row||+t.dataset.col===col));
    const coord=vs[row]+", "+(incidence?es[col]:vs[col]);
    $("matrixReading").textContent=symbol+"("+coord+") = "+A[row][col]+
      "　行和 "+sum(A[row])+"　列和 "+sum(A.map(r=>r[col]));
    const chain=$("matrixChain");
    chain.textContent="";
    if(!paths) return;
    if(!walk) {chain.textContent="没有满足条件的有向链。";return;}
    const select=document.createElement("select");
    select.setAttribute("aria-label","选择有向链");
    values.forEach((_,j)=>select.add(new Option("第 "+(j+1)+" 条，共 "+values.length+" 条",j)));
    select.value=choice;
    select.onchange=()=>{choice=+select.value;showCell();chain.querySelector("select").focus();};
    const detail=document.createElement("span");
    detail.textContent=vs[row]+walk.map(e=>" "+es[e]+" → "+vs[graph.edges[e][1]]).join("");
    chain.append(select,detail);
  }
  function layout(reset) {
    graph=roots?db.matrices[key]:exercise?db.matrices.six:key==="signed"?db.matrices.withoutLoop:db.matrices.four;
    directed=roots||["adj","signed","power"].includes(key);
    incidence=["signed","binary","ends"].includes(key);
    vs=graph.adj.map((_,i)=>(directed||exercise?"x":"y")+ticks[i]);
    es=graph.edges.map((_,i)=>(directed?"a":exercise?"e":"b")+ticks[i]);
    paths=powers?matrixWalks(graph,k):null;
    A=powers?paths.map(r=>r.map(cell=>cell.length)):graph[key];
    symbol=powers?"A"+"⁰¹²³⁴⁵"[k]:incidence?"M":key==="laplace"?"L":"A";
    if(reset){
      [row,col]=roots?[0,key==="diamond"?3:5]:key==="ends"?[3,6]:key==="signed"?[1,0]:key==="laplace"?[0,0]:powers?[2,1]:[0,1];
    }
    choice=0;
    tabs.querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",
      b.dataset.matrix===(key==="binary"&&!exercise?"ends":key)));
    const cols=incidence?es:vs;
    grid.innerHTML='<table aria-label="'+symbol+'"><thead><tr><th>'+symbol+'</th>'+
      cols.map((name,j)=>'<th scope="col" data-col="'+j+'">'+name+'</th>').join("")+
      '</tr></thead><tbody>'+A.map((r,i)=>'<tr><th scope="row" data-row="'+i+'">'+vs[i]+'</th>'+
        r.map((x,j)=>'<td><button type="button" data-cell="'+i+','+j+'" aria-label="'+
          vs[i]+' '+cols[j]+' '+x+'">'+String(x).replace("-","−")+'</button></td>').join("")+
        '</tr>').join("")+'</tbody></table>';
    $("matrixHint").textContent=roots?
      (key==="diamond"?"左图的 A² 不为零，A³=0。":"右图的 A³ 不为零，A⁴=0。")+"两图的特征多项式都是 λ⁶。":powers?"按弧的编号区分有向链。选择矩阵中的元素，可逐条查看对应的有向链。":
      "选择矩阵中的元素，查看对应的顶点和边。";
    if(!exercise&&!powers&&["binary","ends"].includes(key)){
      if(!controls.firstChild) controls.innerHTML='<div class="walkNames"><button data-count="ends">按图 1.63 计数</button><button data-count="binary">按正文定义</button></div>';
      controls.querySelectorAll("button").forEach(b=>{
        b.setAttribute("aria-pressed",b.dataset.count===key);
        b.onclick=()=>{key=b.dataset.count;layout(false);};
      });
    } else if(!powers) controls.textContent="";
    showCell();
  }
  if(powers){
    controls.innerHTML='<label>选择链长 <select id="powerPick">'+
      [0,1,2,3,4,5].map(n=>'<option value="'+n+'">k = '+n+'</option>').join("")+'</select></label>';
    $("powerPick").value=k;
    $("powerPick").onchange=e=>{k=+e.target.value;layout(false);};
  }
  tabs.querySelectorAll("button").forEach(b=>b.onclick=()=>{key=b.dataset.matrix;layout(true);});
  grid.onclick=e=>{
    const target=e.target.closest("[data-cell]");
    if(!target)return;
    [row,col]=target.dataset.cell.split(",").map(Number);choice=0;showCell();
  };
  layout(true);
}

const powerModes = {
  "def-1.10-p71-1":"pageA","def-1.10-p71-2":"pageA","def-1.10-p71-3":"pageA",
  "text-1.10-powers":"pageA","def-1.10-p72-1":"pageA","def-1.10-p72-2":"pageA",
  "ex-1.10.1":"A","ex-1.10.2":"B","thm-1.10.3":"A","cor-1.10.1.2":"exerciseB",
  "problem-1.10.2":"exerciseA","problem-1.10.3":"slow","problem-1.10.4":"sixThree"
};
function powerDrawing(A, row, col, path, key) {
  const n=A.length, r=99, xy=A.map((_,i)=>{
    const a=-Math.PI/2+2*Math.PI*i/n;
    return [155+r*Math.cos(a),140+r*Math.sin(a)];
  });
  if(n===4) xy.splice(0,n,[56,46],[254,46],[254,224],[56,224]);
  if(n===4&&["exerciseB","B","A"].includes(key))xy.splice(0,n,[56,46],[56,224],[254,224],[254,46]);
  if(n===2) xy.splice(0,n,[76,140],[234,140]);
  const point=(x,y,dx,dy,scale)=>[x+scale*dx,y+scale*dy].join(",");
  const layers=[[],[]];
  let svg='<svg role="img" aria-label="伴随有向图" viewBox="0 0 310 280"><defs>';
  for(const color of ["accent","warn"])
    svg+='<marker id="pow-'+color+'" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="10" markerHeight="8" orient="auto" markerUnits="userSpaceOnUse"><path d="M0,0 L10,4 L0,8 Z" fill="var(--'+color+')"/></marker>';
  svg+='</defs>';
  A.forEach((line,i)=>line.forEach((v,j)=>{
    if(!v)return;
    const [x,y]=xy[i],[u,w]=xy[j], dx=u-x,dy=w-y,len=Math.hypot(dx,dy)||1;
    const active=path.some((z,h)=>h>0&&z===j&&path[h-1]===i);
    const curve=A[j][i]?31:0;
    const mx=(x+u)/2-dy/len*curve,my=(y+w)/2+dx/len*curve;
    const dist=Math.hypot(mx-x,my-y);
    const d=i===j?'M'+(x-11)+','+(y-12)+' c-39,-37 61,-37 22,0':
      'M'+point(x,y,mx-x,my-y,17/dist)+' Q'+mx+','+my+' '+point(u,w,mx-u,my-w,18/dist);
    layers[+active].push('<g class="matrixEdge'+(active?' lit':'')+'" data-arc="'+i+','+j+
      '"><path d="'+d+'" marker-end="url(#pow-'+(active?'warn':'accent')+')"/></g>');
  }));
  svg+=layers.flat().join("");
  xy.forEach(([x,y],i)=>{
    svg+='<g class="matrixNode'+(i===row||i===col?' lit':'')+'" transform="translate('+x+','+y+
      ')"><circle r="16"/><text y="5">'+(i+1)+'</text></g>';
  });
  return svg+'</svg>';
}
function initPowers(mode){
  const labels={pageA:"A · 图 1.65",pageB:"B",exerciseA:"A",exerciseB:"B · 图 1.68",
    A:"Aₙ · 图 1.66",B:"Bₙ · 图 1.67",slow:"Tₙ",sixThree:"六阶反例",fiveFour:"n=5, γ=4",
    sixFive:"n=6, γ=5",fiveSix:"n=5, γ=6"};
  const keys=[["pageA","pageB"],["exerciseA","exerciseB"],["A","B"],["slow"],
    ["sixThree","fiveFour","sixFive","fiveSix"]].find(xs=>xs.includes(mode));
  const tabs=$("matrixTabs"),controls=$("matrixControls"),grid=$("matrixGrid");
  $("matrixPanel").classList.add("powerPanel");
  let key=mode,n=5,k=1,row=0,col=0,A,table,first,letter;
  if(keys.length>1)tabs.innerHTML=keys.map(m=>'<button data-power="'+m+'">'+labels[m]+'</button>').join("");
  function inspect(){
    const B=table[k],count=B[row][col],path=[];
    if(count){
      path.push(row);
      for(let l=k;l>0;l--){
        const next=A[path.at(-1)].findIndex((v,y)=>v&&table[l-1][y][col]>0);
        path.push(next);
      }
    }
    $("matrixPlot").innerHTML=powerDrawing(A,row,col,path,key);
    grid.querySelectorAll("[data-cell]").forEach(b=>{
      const [i,j]=b.dataset.cell.split(",").map(Number);
      b.setAttribute("aria-pressed",row===i&&col===j);
    });
    grid.querySelectorAll("th").forEach(t=>t.classList.toggle("marked",
      +t.dataset.row===row||+t.dataset.col===col));
    $("matrixReading").textContent=letter+"^"+k+" ("+(row+1)+", "+(col+1)+") = "+count;
    $("matrixChain").textContent=count?path.map(i=>i+1).join(" → "):"没有满足条件的有向链。";
    $("matrixHint").textContent="选择矩阵中的元素，查看对应的一条有向链。"+
      (B.some(r=>r.some(x=>x>=100))?"表中的 + 表示数值不小于 100。点选可查看确切数值。":"");
  }
  function show(){
    const B=table[k], zeros=B.flat().filter(x=>x===0).length;
    $("powerPick").value=k;
    $("powerPrev").disabled=k<=1;
    $("powerNext").disabled=k+1>=table.length;
    $("zeroCount").textContent=zeros?"还有 "+zeros+" 个零元素":"所有元素均为正";
    $("zeroCount").classList.toggle("positive",!zeros);
    const symbol=letter+"^"+k;
    grid.innerHTML='<table aria-label="'+symbol+'"><thead><tr><th>'+letter+'<sup>'+k+'</sup></th>'+
      B.map((_,j)=>'<th scope="col" data-col="'+j+'">'+(j+1)+'</th>').join("")+
      '</tr></thead><tbody>'+B.map((r,i)=>'<tr><th scope="row" data-row="'+i+'">'+(i+1)+'</th>'+
        r.map((x,j)=>'<td><button type="button" class="'+(x?"nonzero":"zero")+'" data-cell="'+i+','+j+
          '" aria-label="'+(i+1)+' '+(j+1)+' '+x+'">'+(x>=100?"+":x)+'</button></td>').join("")+
        '</tr>').join("")+'</tbody></table>';
    inspect();
  }
  function reset(){
    const family=["A","B","slow"].includes(key), start=key==="slow"?5:2;
    const data=db.powers[key];
    A=family?data[n-start]:data;
    n=A.length;
    letter=["B","pageB","exerciseB"].includes(key)?"B":"A";
    const I=A.map((line,i)=>line.map((_,j)=>+(i===j)));
    table=[I];
    first=0;
    for(let l=1;l<=(n-1)**2+2;l++){
      const next=table.at(-1).map(r=>r.map((_,j)=>r.reduce((s,v,i)=>s+v*A[i][j],0)));
      table.push(next);
      if(!first&&next.every(r=>r.every(x=>x>0)))first=l;
      if(first&&l>first)break;
    }
    k=first||1;
    row=0;col=0;
    const missing=table[Math.max(1,k-1)].flat().indexOf(0);
    if(missing>=0){row=Math.floor(missing/n);col=missing%n;}
    tabs.querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",b.dataset.power===key));
    controls.innerHTML=(family?'<label>阶数 <select id="orderPick">'+data.map((_,i)=>
      '<option value="'+(start+i)+'">n = '+(start+i)+'</option>').join("")+'</select></label>':"")+
      '<div><button id="powerPrev" aria-label="上一次幂">−</button><label>幂次 <select id="powerPick">'+
      table.slice(1).map((_,i)=>'<option value="'+(i+1)+'">k = '+(i+1)+'</option>').join("")+
      '</select></label><button id="powerNext" aria-label="下一次幂">+</button></div>'+
      (first?'<button id="powerFirst">首次全正　γ = '+first+'</button>':'<b>非本原</b>')+
      '<output id="zeroCount" aria-live="polite"></output>';
    if(family){
      $("orderPick").value=n;
      $("orderPick").onchange=e=>{n=+e.target.value;reset();$("orderPick").focus();};
    }
    $("powerPick").onchange=e=>{k=+e.target.value;show();};
    $("powerPrev").onclick=()=>{k--;show();};
    $("powerNext").onclick=()=>{k++;show();};
    if(first)$("powerFirst").onclick=()=>{k=first;show();};
    show();
  }
  grid.onclick=e=>{
    const b=e.target.closest("[data-cell]");
    if(b){[row,col]=b.dataset.cell.split(",").map(Number);inspect();}
  };
  tabs.querySelectorAll("button").forEach(b=>b.onclick=()=>{key=b.dataset.power;reset();});
  reset();
}

function tourPanel() {
  return '<figure id="tourPanel"><div class="walkNames">'+
    ["Petersen 图","Tietze 图","删去一个顶点"].map((s,i)=>
      '<button type="button" data-tour="'+i+'">'+s+'</button>').join("")+
    '</div><div id="tourPlot"></div><div class="routeChoice">'+
    '<label><span id="tourAction"></span> <select id="tourPick"></select></label>'+
    '<button type="button" id="tourToggle"></button></div>'+
    '<output id="tourText" aria-live="polite"></output><figcaption id="tourCaption"></figcaption></figure>';
}
function initTours(mode) {
  let original=false;
  const buttons=$("tourPanel").querySelectorAll("[data-tour]"), pick=$("tourPick");
  function renderChoices(i) {
    original=false;
    mode=i;
    buttons.forEach(b=>b.setAttribute("aria-pressed",Number(b.dataset.tour)===i));
    $("tourAction").textContent=i===2?"删去的顶点":"添加的边";
    const g=db.tours[i===1?1:0];
    pick.replaceChildren(...(i===2?g.deletions:g.paths).map((path,j)=>
      new Option(i===2?label(j):label(path[0])+" — "+label(path.at(-1)),String(j))));
    renderGraph();
  }
  const label=v=>String(mode===1?v+1:(v+1)%10);
  function renderGraph() {
    const cut=mode===2, i=Number(pick.value), g=db.tours[mode===1?1:0];
    const route=cut?g.deletions[i]:g.paths[i];
    const from=route[0], to=route.at(-1), removed=cut&&!original?i:-1;
    const points=Array.from({length:g.size},(_,v)=>{
      if(mode===1 && (v===0||v>=10))return ({0:[209,25],10:[131,25],11:[170,65]})[v];
      const t=(v%5)*Math.PI*2/5, r=v<5?144:72;
      return [Math.round(170+r*Math.sin(t)),Math.round((mode===1?175:165)-r*Math.cos(t))];
    });
    const key=(a,b)=>a<b?a*16+b:b*16+a;
    const active=new Set(original?[]:route.slice(1).map((v,k)=>key(route[k],v)));
    const path=(a,b,cls,cmd)=>'<path data-a="'+a+'" data-b="'+b+'" class="'+cls+
      '" d="M'+points[a]+' '+cmd+' '+points[b]+'"/>';
    let drawing=g.edges.filter(([a,b])=>a!==removed&&b!==removed).map(([a,b])=>
      path(a,b,original?"plain":active.has(key(a,b))?"chosen":"unused","L")).join("");
    if(!original&&!cut) {
      const [x,y]=points[from],[u,v]=points[to],d=Math.hypot(y-v,x-u);
      let bend="L", best=-Infinity;
      for(const k of [0,28,-28,52,-52,82,-82,114,-114]) {
        const cx=(x+u)/2+k*(v-y)/d,cy=(y+v)/2+k*(x-u)/d;
        let clearance=30;
        for(let step=1;step<32;step++) {
          const t=step/32,s=1-t,px=s*s*x+2*s*t*cx+t*t*u,py=s*s*y+2*s*t*cy+t*t*v;
          clearance=Math.min(clearance,px,340-px,py,320-py);
          points.forEach(([a,b],j)=>{
            if(j!==from&&j!==to)clearance=Math.min(clearance,Math.hypot(px-a,py-b));
          });
        }
        const score=Math.min(clearance,21)-Math.abs(k)*0.03;
        if(score>best){best=score;bend=k?"Q"+cx+","+cy:"L";}
      }
      drawing+=path(from,to,"added",bend);
    }
    drawing+=points.map(([x,y],j)=>{
      if(j===removed)return "";
      const mark=!original&&!cut&&(j===from||j===to);
      return '<g class="'+(mark?"endpoint":"")+'" transform="translate('+x+' '+y+')">'+
        '<circle r="13"/><text y="5">'+label(j)+'</text></g>';
    }).join("");
    const description=original?"原图不含 Hamilton 圈。":(cut?route:route.concat(from)).map(label).join(" → ");
    $("tourPlot").innerHTML='<svg viewBox="0 0 340 320" role="img" aria-label="'+
      (mode===1?"Tietze 图":"Petersen 图")+' · '+description+'">'+drawing+'</svg>';
    $("tourToggle").textContent=original?"显示 Hamilton 圈":"显示原图";
    $("tourText").textContent=description;
    $("tourCaption").textContent=(cut?"删去一个顶点后，其余九个顶点导出的子图含有一个 Hamilton 圈。":
      "选一条缺边，查看添加该边后经过每个顶点的圈。虚线表示新添加的边。")+"图和圈的顶点顺序由 Lean 导出。编号按本站图示。";
  }
  buttons.forEach(b=>b.onclick=()=>renderChoices(Number(b.dataset.tour)));
  pick.onchange=()=>{original=false;renderGraph();};
  $("tourToggle").onclick=()=>{original=!original;renderGraph();};
  renderChoices(mode);
}

function networkPanel() {
  const choices=db.networks.map(({family,n},i)=>
    '<button type="button" data-network="'+i+'">'+family+'(2,'+n+')</button>').join("");
  return '<figure id="networkPanel"><div class="walkNames" aria-label="选择有向图">'+choices+'</div>'+
    '<div id="networkPlot" class="figures"></div><div class="routeChoice">'+
    '<label>起点 <select id="origin"></select></label>'+
    '<button type="button" id="swapEnds" aria-label="交换起点与终点" title="交换起点与终点">⇄</button>'+
    '<label>终点 <select id="destination"></select></label></div>'+
    '<output id="routeText" aria-live="polite"></output>'+
    '<figcaption>选择两个顶点，查看从起点到终点的一条最短路。图由 Lean 导出的端点表绘制，最短路由浏览器计算。</figcaption></figure>';
}
function shortestRoute(edges, from, to) {
  const parent=new Map([[from,null]]), queue=[from];
  for(const u of queue) {
    if(u===to) break;
    for(const [a,v] of edges) {
      if(u!==a || parent.has(v)) continue;
      queue.push(v);
      parent.set(v,u);
    }
  }
  if(!parent.has(to)) return [];
  const route=[];
  for(let v=to;v!==null;v=parent.get(v)) route.push(v);
  return route.reverse();
}
function initNetwork(i) {
  const {family,n,vertices,edges}=db.networks[i];
  const start=$("origin"), end=$("destination"), plot=$("networkPlot");
  $("networkPanel").querySelectorAll("[data-network]").forEach((b,j)=>{
    b.setAttribute("aria-pressed",String(j===i));
    b.onclick=()=>initNetwork(j);
  });
  plot.innerHTML=drawExercise({name:family,vertices,edges,directed:true,n});
  const svg=plot.querySelector("svg");
  const marker=svg.querySelector("marker").cloneNode(true);
  marker.id="routeArrow";
  marker.querySelector("polygon").setAttribute("fill","var(--warn)");
  marker.setAttribute("markerWidth","3.8");
  marker.setAttribute("markerHeight","3.4");
  svg.querySelector("defs").append(marker);
  const options=vertices.map(v=>'<option>'+v+'</option>').join("");
  start.innerHTML=end.innerHTML=options;
  start.value=vertices.find(v=>shortestRoute(edges,v,vertices[0]).length===n+1);
  end.value=vertices[0];
  let choosing=start;
  function paint() {
    const route=shortestRoute(edges,start.value,end.value);
    svg.querySelectorAll("path").forEach(p=>{
      const step=route.indexOf(p.dataset.u);
      const on=step>=0 && route[step+1]===p.dataset.v;
      p.classList.toggle("onRoute",on);
      p.setAttribute("marker-end","url(#"+(on?"routeArrow":"arrow"+family)+")");
      if(on) svg.insertBefore(p,svg.querySelector("g"));
    });
    svg.querySelectorAll("g").forEach(g=>{
      const v=g.textContent;
      g.classList.toggle("onRoute",route.includes(v));
      g.classList.toggle("endpoint",v===start.value || v===end.value);
    });
    $("routeText").textContent=route.join(" → ")+"　距离 "+(route.length-1)+" / 直径 "+n;
  }
  svg.querySelectorAll("g").forEach(g=>{
    g.onclick=()=>{
      choosing.value=g.textContent;
      choosing=choosing===start?end:start;
      paint();
    };
  });
  start.onchange=end.onchange=paint;
  $("swapEnds").onclick=()=>{
    [start.value,end.value]=[end.value,start.value];
    choosing=start;
    paint();
  };
  paint();
}
function walkPanel() {
  const names = db.figure126.walks.map((w,i)=>
    '<button type="button" data-walk="'+i+'" aria-pressed="false">'+w.name+'</button>').join("");
  return '<figure id="walkPanel"><div class="walkNames" aria-label="选择序列">'+names+'</div>'+
    '<div id="walkPlot"></div><div id="walkText"></div>'+
    '<div class="walkNav"><button id="walkBack" type="button">上一步</button>'+
    '<output id="walkStatus" aria-live="polite"></output>'+
    '<button id="walkNext" type="button">下一步</button></div></figure>';
}
function initWalkPanel() {
  const {arcs, walks}=db.figure126;
  const xy=[null,[40,53],[78,233],[304,233],[342,53],[191,91]];
  const labels=[null,[109,55],[191,20],[273,55],[354,147],[286,136],[267,159],[191,252],[115,155],[36,147]];
  const mark=i=>"₀₁₂₃₄₅₆₇₈₉"[i];
  const controls=Array.from($("walkPanel").querySelectorAll("[data-walk]"));
  let index=0, step=1;
  function paint() {
    const w=walks[index], vs=w.vertices, es=w.edges, n=es.length;
    const e=es[step-1], u=vs[step-1], v=vs[step];
    const reverse=!!e && arcs[e-1][0]!==u;
    controls.forEach((b,k)=>b.setAttribute("aria-pressed",k===index?"true":"false"));
    const defs=["base","visited","active"].map(s=>
      '<marker id="tip-'+s+'" refX="6" refY="3" markerWidth="7" markerHeight="6" orient="auto">'+
      '<path class="'+s+'" d="M0,0 L6,3 L0,6 L1,3Z"/></marker>').join("");
    const paths=arcs.map(([a,b],j)=>{
      const i=j+1, [x,y]=xy[a], [xx,yy]=xy[b], [lx,ly]=labels[i];
      const status=e===i?"active":es.slice(0,step).includes(i)?"visited":"base";
      const bend=i===4||i===5 ? 28/Math.hypot(yy-y,xx-x) : 0;
      const cx=(x+xx)/2-bend*(yy-y), cy=(y+yy)/2+bend*(xx-x);
      const k=a===b?0:18/Math.hypot(cx-xx,cy-yy);
      const d=a===b?"M206 83 C263 14 119 14 176 83":
        "M"+x+" "+y+" Q"+cx+" "+cy+" "+(xx+k*(cx-xx))+" "+(yy+k*(cy-yy));
      return '<g class="'+status+'"><path data-arc="'+i+'" d="'+d+'" marker-end="url(#tip-'+status+')"/>'+
        '<text x="'+lx+'" y="'+ly+'">a'+mark(i)+'</text></g>';
    }).join("");
    const nodes=xy.slice(1).map(([x,y],i)=>
      '<g class="walkNode '+(v===i+1?'here':'')+'" transform="translate('+x+','+y+')">'+
      '<circle r="16"/><text y="5">x'+mark(i+1)+'</text></g>').join("");
    const text=es.map((a,i)=>'<button type="button" data-step="'+(i+1)+'" aria-pressed="'+(step===i+1)+
      '">a'+mark(a)+' x'+mark(vs[i+1])+'</button>').join("");
    $("walkPlot").innerHTML='<svg viewBox="0 0 382 268" role="img" aria-label="图 1.26 · '+w.name+
      '"><defs>'+defs+'</defs>'+paths+nodes+'</svg>';
    if(!$("walkText").hasChildNodes()){
      $("walkText").innerHTML='<button type="button" data-step="0">x'+mark(vs[0])+'</button>'+text;
      $("walkText").querySelectorAll("button").forEach(b=>b.onclick=()=>{step=+b.dataset.step;paint()});
    }
    $("walkText").querySelectorAll("button").forEach((b,i)=>b.setAttribute("aria-pressed",String(i===step)));
    $("walkStatus").textContent=step===0?"起点 x"+mark(v):step+" / "+n+"　x"+mark(u)+" → x"+mark(v)+
      (reverse?"（反向）":u===v?"（环）":"");
    $("walkBack").disabled=step===0;
    $("walkNext").disabled=step===n;
  }
  controls.forEach((b,i)=>b.onclick=()=>{index=i;step=1;$("walkText").replaceChildren();paint()});
  $("walkBack").onclick=()=>{step--;paint()};
  $("walkNext").onclick=()=>{step++;paint()};
  paint();
}
const viewNames = ["图 1.2（a）","图 1.2（b）","图 1.2（c）","图 1.3（左）","图 1.3（右）","习题附图（一）","习题附图（二）","习题附图（三）"];
function comparison() {
  return '<select id="viewChoice" aria-label="选择图形表示">'+viewNames.map((name,i)=>
    '<option value="'+i+'">'+name+'</option>').join("")+'</select><div class="figures" id="compare"></div>';
}
function showView(i) {
  const circle = (n,r) => Array.from({length:n}, (_,j) => {
    const a=(2*j/n-.5)*Math.PI;
    return [r*Math.cos(a),r*Math.sin(a)];
  });
  const pentagons=[...circle(5,129),...circle(5,62)];
  const nonagon=[...circle(9,128),[0,0]];
  const layouts=[
    [[-63,-85],[63,-85],[-127,-54],[127,-54],[-28,0],[28,0],[-127,54],[127,54],[-63,85],[63,85]],
    nonagon,pentagons,pentagons,nonagon,
    [[0,-123],[-84,-35],[0,-35],[84,-35],[-32,42],[32,42],[-127,75],[127,75],[-55,108],[55,108]],
    [[0,-120],[0,-46],[-63,-8],[63,-8],[0,30],[-64,68],[64,68],[-127,110],[0,110],[127,110]],
    circle(10,133)
  ];
  const label=v=>(v<5?"x":"y")+(v%5+1);
  const one = ({nodes,edges}, points, name, view) => {
    const bends=view===6?{"1,8":"Q-50 40","2,6":"Q36 -4","3,5":"Q36 72"}:{};
    const arcs=edges.map(([u,v])=>{
      const command=bends[[u,v]] || "L";
      return '<path data-pair="'+nodes[u]+' '+nodes[v]+'" d="M'+points[u]+' '+command+' '+points[v]+'"/>';
    }).join("");
    const marks=nodes.map((v,j)=>
      '<g data-node="'+v+'" tabindex="0" role="button" aria-label="'+label(v)+'" transform="translate('+points[j]+')">'+
      '<circle r="15"/><text y="4">'+label(v)+'</text></g>').join("");
    return '<figure><svg viewBox="-155 -155 310 310" aria-label="'+name+'">'+arcs+marks+'</svg><figcaption>'+name+'</figcaption></figure>';
  };
  const panel=$("compare");
  const standard=db.views[2];
  panel.innerHTML=one(db.views[i],layouts[i],viewNames[i],i)+one(standard,pentagons,"Petersen 图",2);
  function highlight(e){
    const el=e.target.closest("[data-node]");
    if(!el)return;
    const vertex=el.dataset.node;
    for(const node of panel.querySelectorAll("g"))
      node.classList.toggle("chosen",node.dataset.node===vertex);
    for(const edge of panel.querySelectorAll("path"))
      edge.classList.toggle("chosen",edge.dataset.pair.split(" ").includes(vertex));
  }
  panel.onpointerover=panel.onclick=panel.onfocusin=highlight;
  panel.onkeydown=e=>{ if(["Enter"," "].includes(e.key)){e.preventDefault();highlight(e)} };
}
$("logo").innerHTML=graph(false);
for(const s of db.sections) {
  const level=s.section.split(".").length;
  if(level<=2) $("sec").add(new Option(level===1 ? "第 "+s.section+" 章　"+s.title : "　"+s.section+"　"+s.title,s.section));
}
for(const k of ["定理","推论","术语","例","习题","命题","引理","公式","算法","猜想","正文","补充"]) $("kind").add(new Option(k,k));
for(const [k,v] of Object.entries(states)) if(all.some(r => r.state===k)) $("state").add(new Option(v,k));
function renderList() {
  let s="", last="";
  for(const r of filtered) {
    if(last!==r.section) {
      last=r.section;
      s+='<h3>'+last+'　'+escapeHTML(sections[last])+'</h3>';
    }
    const active=r===selected;
    s+='<a href="#'+r.id+'" class="item'+(active?' active':'')+'"'+(active?' aria-current="true"':'')+
      '><div class="between"><span>'+escapeHTML(heading(r))+' · 第 '+r.page+' 页</span><small class="'+r.state+'">'+states[r.state]+'</small></div>'+
      (r.title?'<strong>'+escapeHTML(r.title)+'</strong>':'')+'</a>';
  }
  $("results").innerHTML=s||'<p style="padding:16px">没有匹配的条目。可清除筛选或缩短关键词。</p>';
  $("count").textContent=filtered.length.toLocaleString()+" 条 · "+filtered.filter(r=>r.declarations).length+" 条有代码";
}
function centerItem() {
  const list=$("results"), a=list.querySelector(".active");
  if(!a)return;
  const top=a.getBoundingClientRect().top-list.getBoundingClientRect().top;
  if(top<45 || top+a.offsetHeight>list.clientHeight) list.scrollTop+=top-list.clientHeight*.32;
}
function syntax(s) {
  return escapeHTML(s).replace(/\b(?:namespace|theorem|lemma|def|abbrev|noncomputable|structure|where|by|if|then|else|fun|intro|apply|have|exact|rw|simp|using|obtain|refine|cases|rintro|constructor|induction|rcases|with|show|let|calc|simpa|omega|decide)\b/g,"<em>$&</em>").replace(/\b\d+\b/g,"<i>$&</i>");
}
function declaration(n) {
  const d=db.declarations[n], link=repo+"/blob/"+rev+"/"+d.path+"#L"+d.start+"-L"+d.end;
  return '<section class="codebox"><div class="codehead"><b>'+escapeHTML(n)+'</b><div><button data-code="'+escapeHTML(n)+'">复制代码</button>'+
    '<a rel="noopener" target="_blank" href="'+link+'">源码 ↗</a></div></div>'+
    '<pre><code>'+syntax(d.source)+'</code></pre><details><summary>完整类型与公理依赖</summary><pre>'+escapeHTML(d.signature)+'</pre>'+
    '<span>'+escapeHTML(d.axioms.join(" · ")||"无公理依赖")+'</span></details></section>';
}
const formula = {
  "thm-4.3.1":"κ(D) ≤ λ(D) ≤ δ(D)",
  "cor-4.3.1.1":"κ(G) ≤ λ(G) ≤ δ(G)",
  "cor-4.3.1.2":"κ(G) ≤ λ(G) ≤ 5",
  "ex-4.3.1":"d(D) ≤ 2　⇒　λ(D) = δ(D)",
  "thm-3.1.2":"∑<sub>f ∈ F(G)</sub> d<sub>G</sub>(f) = 2ε(G)",
  "thm-3.1.3":"ν − ε + φ = 2",
  "cor-3.1.3.1":"ν − ε + φ = 1 + ω",
  "problem-3.1.6":"5φ₁ + 4φ₂ + 3φ₃ + 2φ₄ + φ₅ − φ₇ − 2φ₈ − ⋯ = 12",
  "thm-1.3.2":'<math display="block"><mrow><munder><mo>∑</mo><mrow><mi>x</mi><mo>∈</mo><mi>V</mi></mrow></munder><msub><mi>d</mi><mi>G</mi></msub><mo stretchy="false">(</mo><mi>x</mi><mo stretchy="false">)</mo><mo>=</mo><mn>2</mn><mo stretchy="false">∣</mo><mi>E</mi><mo stretchy="false">∣</mo></mrow></math>',
  "thm-1.3.1":"∑<sub>x ∈ V</sub> d⁺(x) = ∑<sub>x ∈ V</sub> d⁻(x) = |E|",
  "thm-6.1.2":"χ(G) ≤ Δ(G) + 1",
  "thm-5.1.1":"|S| ≤ |N(S)|　(∀ S ⊆ X)",
  "thm-7.3.3":"g = yx⁻¹　⇒　gx = y"
};
function pdfLocation() {
  const p=Number(selected.page)+db.pdfOffset;
  $("pageName").textContent="PDF 第 "+p+" 页";
  $("tab").href=pdfURL+"#page="+p;
  if(!$("viewer").hidden) {
    const frame=$("reader").cloneNode(false);
    frame.src=$("tab").href+"&navpanes=0&view=FitH";
    $("reader").replaceWith(frame);
  }
}
function renderDetail() {
  const r=selected, i=filtered.indexOf(r);
  $("prev").disabled=i<=0;
  $("next").disabled=i<0||i===filtered.length-1;
  if(!r || i<0){
    $("detail").innerHTML="<p>没有匹配的条目。</p>";
    $("share").disabled=true;
    return;
  }
  $("share").disabled=false;
  document.title=(r.title||heading(r))+" · 图论及其应用 · Lean 4";
  const sec=r.section, ch=chapter(r);
  const sub=sec==="7.4" ? db.sections.filter(s=>s.section.startsWith("7.4.")&&+s.page<=+r.page).pop() : null;
  const label=sub?sub.section+" "+sub.title:sec+" "+sections[sec];
  $("detail").innerHTML='<div class="loc">第 '+ch+' 章　'+escapeHTML(sections[ch])+'<b>／</b>'+escapeHTML(label)+'</div>'+
    '<h2><span>'+escapeHTML(heading(r))+'</span>'+(r.title?' '+escapeHTML(r.title):'')+'</h2>'+
    '<div class="meta"><span class="pill '+r.state+'">'+states[r.state]+'</span><span>纸书第 '+r.page+' 页</span>'+
    '<button id="readPage" title="选择本地 PDF 对照阅读">PDF 第 '+(Number(r.page)+db.pdfOffset)+' 页 ↗</button></div>'+
    '<p class="note">'+escapeHTML(r.note || "已收录本条的编号或术语及起始页。暂无对应的 Lean 声明。")+'</p>'+
    (names(r).some(n=>n.startsWith("Xu.UGraph.MapFour."))?
      '<div id="fourProof" class="meta"><a rel="noopener" target="_blank" href="'+repo+'/blob/'+rev+'/vendor/README.md">四色定理的证明来源与移植说明 ↗</a>'+
      '<a rel="noopener" target="_blank" href="https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/blob/20fa34599f5189dd569d96dd22f306c94ab1c446/FourColor/FourColorThm.lean#L49">上游证明 ↗</a>'+
      '<a href="#text-6.3-regions">教材中的面与平面区域</a></div>':'')+
    (formula[r.id]?'<div class="formula">'+formula[r.id]+'</div>':'')+
    (r.id==="ex-1.1.3"?'<figure class="diagram">'+graph(true)+'<figcaption>Petersen 图 · 10 个顶点，15 条边</figcaption></figure>':'')+
    (r.id==="problem-1.1.1"?'<div class="figures">'+db.drawings.map(drawExercise).join("")+'</div>':'')+
    (r.id==="problem-1.2.3"?comparison():"")+
    (r.id==="problem-1.3.11"?'<div class="figures">'+db.ramsey.map(drawExercise).join("")+'</div>':'')+
    (r.id==="text-1.4-figure126"?walkPanel():"")+
    (["ex-1.5.5","cor-1.5.1","eq-1.5.3","eq-1.5.6","def-1.5-p34-1","def-1.5-p34-2"].includes(r.id)?networkPanel():"")+
    (["ex-1.8","text-1.8-petersen","text-1.8-maximal"].includes(r.id)?tourPanel():"")+
    (matrixModes[r.id]||powerModes[r.id]?matrixPanel():"")+
    (Object.hasOwn(treeModes,r.id)?treePanel():"")+
    (r.id==="problem-2.1.8"?moleculePanel():"")+
    (dmpSets[r.id]?dmpPanel(dmpSets[r.id]):"")+
    (["thm-3.4.2","text-3.4-figure325","text-3.4-flags","text-3.4-rigid","text-3.4-literal",
      "eq-3.4.8","text-3.4-cases","def-3.4-p151-1","def-3.4-p151-2"].includes(r.id)?solidPanel():"")+
    (["problem-3.2.10","text-3.2-pentagon","def-3.2-p146-3"].includes(r.id)?prismPanel():"")+
    (r.id==="text-3.2-split5"?portsPanel():"")+
    (dualViews[r.id]?dualPanel(dualViews[r.id]):"")+
    (baseViews.has(r.id)?basesPanel():"")+
    (r.id==="problem-3.2.8"?sixPanel():"")+
    (diamondViews.has(r.id)?diamondPanel():"")+
    (splitViews.has(r.id)?splitPanel():"")+
    (bridgeViews.has(r.id)||minorViews.has(r.id)?branchPanel(minorViews.has(r.id)):"")+
    (r.section==="4.1"||packingViews.has(r.id)?flowPanel():"")+
    (Object.hasOwn(boardViews,r.id)?dominoPanel():"")+
    (["text-6.1-kempe","text-6.1-figure66","text-6.1-swap","thm-6.1.4"].includes(r.id)?kempePanel():"")+
    (["text-6.1-blocks","text-6.1-order","ex-6.1.4"].includes(r.id)?monotonePanel():"")+
    (listPensViews.has(r.id)?listPensPanel():"")+
    (atlasViews.has(r.id)?atlasPanel():"")+
    (raceViews.has(r.id)?racePanel():"")+
    (taitViews.has(r.id)?taitPanel():"")+
    (auditViews.has(r.id)?auditPanel():"")+
    (rimInkViews.has(r.id)?rimInkPanel():"")+
    (inkFlowViews.has(r.id)?inkFlowPanel():"")+
    (petActViews.has(r.id)?petActPanel():"")+
    (cirStepsViews.has(r.id)?cirStepsPanel():"")+
    (semiViews.has(r.id)?semiPanel():"")+
    (atomViews.has(r.id)?atomPanel():"")+
    (pairCutViews.has(r.id)?pairCutPanel():"")+
    (cayViews.has(r.id)?cayPanel():"")+
    (frViews.has(r.id)?frPanel():"")+
    (involViews.has(r.id)?involPanel():"")+
    (vt6Views.has(r.id)?vt6Panel():"")+
    (boxDemoViews.has(r.id)?boxDemoPanel():"")+
    (boxCutViews.has(r.id)?boxCutPanel():"")+
    (boxRingViews.has(r.id)?boxRingPanel():"")+
    (swapShowViews.has(r.id)?swapShowPanel():"")+
    (altNetViews.has(r.id)?altNetPanel():"")+
    (swapFamilyViews.has(r.id)?swapFamilyPanel():"")+
    (portNetViews.has(r.id)?portNetPanel():"")+
    (portCutViews.has(r.id)?portCutPanel():"")+
    (rotateBitsViews.has(r.id)?rotateBitsPanel():"")+
    (portSwapViews.has(r.id)?portSwapPanel():"")+
    (cubeNetViews.has(r.id)?cubeNetPanel():"")+
    (cliqueNetViews.has(r.id)?cliqueNetPanel():"")+
    (lexNetViews.has(r.id)?lexNetPanel():"")+
    (distNetViews.has(r.id)?distNetPanel():"")+
    (polyaViews.has(r.id)?polyaPanel():"")+
    (hsNetViews.has(r.id)?hsNetPanel():"")+
    (dsNetViews.has(r.id)?dsNetPanel():"")+
    (mooreChartViews.has(r.id)?mooreChartPanel():"")+
    (triFlowViews.has(r.id)?triFlowPanel():"")+
    (kwFlowViews.has(r.id)?kwFlowPanel():"")+
    (nineGridViews.has(r.id)?nineGridPanel():"")+
    (quatNetViews.has(r.id)?quatNetPanel():"")+
    (orbitBoxViews.has(r.id)?orbitBoxPanel():"")+
    (edgeWalkViews.has(r.id)?edgeWalkPanel():"")+
    (orbitAuditViews.has(r.id)?orbitAuditPanel():"")+
    (grayLiftViews.has(r.id)?grayLiftPanel():"")+
    (satNetViews.has(r.id)?satNetPanel():"")+
    (tourLinesViews.has(r.id)?tourLinesPanel():"")+
    (twoMatchViews.has(r.id)?twoMatchPanel():"")+
    (delayedViews.has(r.id)?delayedPanel():"")+
    (splitSevenViews.has(r.id)?splitSevenPanel():"")+
    (sixMapViews.has(r.id)?sixMapPanel():"")+
    (shortPlaneViews.has(r.id)?shortPlanePanel():"")+
    (bandsViews.has(r.id)?bandsPanel():"")+
    (twinViews.has(r.id)?twinPanel():"")+
    (squareViews.has(r.id)?squarePanel(r.id):"")+
    (allTenViews.has(r.id)?allTenPanel():"")+
    (insideViews.has(r.id)?insidePanel():"")+
    (latticeViews.has(r.id)?latticePanel():"")+
    (axmatchViews.has(r.id)?axmatchPanel():"")+
    (axcrossViews.has(r.id)?axcrossPanel():"")+
    (totalViews.has(r.id)?totalPanel():"")+
    (vizingViews.has(r.id)?vizingPanel():"")+
    (edgeViews.has(r.id)?edgePenPanel():"")+
    (diagonalViews.has(r.id)?diagonalPanel():"")+
    (countViews.has(r.id)?chromaPanel():"")+
    (Object.hasOwn(colorViews,r.id)?colorPanel():"")+
    (["text-6.1-hajos","text-6.1-pairs"].includes(r.id)?hajosPanel():"")+
    (Object.hasOwn(salesViews,r.id)?salesPanel():"")+
    (r.section==="5.4"&&r.state!=="indexed"?(scheduleIds.has(r.id)||marriageIds.has(r.id)?
      pairingPanel(marriageIds.has(r.id)):assignmentPanel()):"")+
    (Object.hasOwn(matchViews,r.id)?matchPanel():"")+
    (Object.hasOwn(descentViews,r.id)?descentPanel(descentViews[r.id]):"")+
    (levelViews.has(r.id)?levelPanel():"")+
    (Object.hasOwn(tileViews,r.id)?tilePanel():"")+
    (["text-4.7-table42","text-4.7-table43"].includes(r.id)?tileTable(r.id):"")+
    ((postViews.has(r.id)||undirectedMailViews.has(r.id))?postPanel():"")+
    (priceViews.has(r.id)?pricePanel():"")+
    (sequenceViews.has(r.id)?sequencePanel():"")+
    (labelViews.has(r.id)?labelPanel():"")+
    (fanViews.has(r.id)?fanPanel():"")+
    (["ex-4.3.3","problem-4.3.8"].includes(r.id)?cubePanel():"")+
    (parameterViews.has(r.id)?parameterPanel():"")+
    (shortcutViews.has(r.id)?shortcutPanel():"")+
    (separatorViews.has(r.id)?separatorPanel():"")+
    (contractionViews.has(r.id)?contractionPanel():"")+
    (gridViews[r.id]?gridPanel():"")+
    (faceViews.has(r.id)?facePanel():"")+
    (r.section==="2.6"&&+r.page<=124?circuitPanel():"")+
    (routeModes[r.id]?routePanel():"")+
    (r.id in puzzleModes?puzzlePanel():"")+
    (mstModes[r.id]?mstPanel():"")+
    (countModes[r.id]?countPanel(countModes[r.id]):"")+
    (vectorModes[r.id]?vectorPanel():"")+
    names(r).map(declaration).join("")+
    (r.state==="indexed"?'<p class="loc">条目标识　'+r.id+'　·　<a href="'+repo+'/blob/'+rev+'/catalog/targets.tsv" rel="noopener" target="_blank">查看清单 ↗</a></p>':'');
  if($("networkPanel"))initNetwork(r.id==="def-1.5-p34-2"?5:2);
  if($("walkPanel"))initWalkPanel();
  if($("molecule"))initMolecules();
  if($("dmpPanel"))initDmp(dmpSets[r.id]);
  if($("transferPanel"))initTransfer();
  if($("solidPanel"))initSolid(r.id);
  if($("prismPanel"))initPrism();
  if($("portsPanel"))initPorts();
  if($("dualPanel"))initDual(dualViews[r.id]);
  if($("basesPanel"))initBases();
  if($("sixPanel"))initSix();
  if($("diamondPanel"))initDiamond();
  if($("splitPanel"))initSplit();
  if($("branchPanel"))initBranch(minorViews.has(r.id));
  if($("flowPanel"))initFlow(r.id);
  if($("dominoPanel"))initDomino(r.id);
  if($("listPensPanel"))initListPens(r.id);
  if($("atlasPanel"))initAtlas(r.id);
  if($("racePanel"))initRace(r.id);
  if($("taitPanel"))initTait(r.id);
  if($("auditPanel"))initAudit(r.id);
  if($("rimInkPanel"))initRimInk(r.id);
  if($("inkFlowPanel"))initInkFlow(r.id);
  if($("petActPanel"))initPetAct(r.id);
  if($("cirStepsPanel"))initCirSteps(r.id);
  if($("semiPanel"))initSemi(r.id);
  if($("atomPanel"))initAtom(r.id);
  if($("pairCutPanel"))initPairCut(r.id);
  if($("cayPanel"))initCay(r.id);
  if($("frPanel"))initFr(r.id);
  if($("involPanel"))initInvol(r.id);
  if($("vt6Panel"))initVt6(r.id);
  if($("boxDemoPanel"))initBoxDemo(r.id);
  if($("boxCutPanel"))initBoxCut(r.id);
  if($("boxRingPanel"))initBoxRing(r.id);
  if($("swapShowPanel"))initSwapShow(r.id);
  if($("altNetPanel"))initAltNet(r.id);
  if($("swapFamilyPanel"))initSwapFamily(r.id);
  if($("portNetPanel"))initPortNet(r.id);
  if($("portCutPanel"))initPortCut(r.id);
  if($("rotateBitsPanel"))initRotateBits(r.id);
  if($("portSwapPanel"))initPortSwap(r.id);
  if($("cubeNetPanel"))initCubeNet(r.id);
  if($("cliqueNetPanel"))initCliqueNet(r.id);
  if($("lexNetPanel"))initLexNet(r.id);
  if($("distNetPanel"))initDistNet(r.id);
  if($("polyaPanel"))initPolya(r.id);
  if($("hsNetPanel"))initHsNet(r.id);
  if($("dsNetPanel"))initDsNet(r.id);
  if($("mooreChartPanel"))initMooreChart(r.id);
  if($("triFlowPanel"))initTriFlow(r.id);
  if($("kwFlowPanel"))initKwFlow(r.id);
  if($("nineGridPanel"))initNineGrid(r.id);
  if($("quatNetPanel"))initQuatNet(r.id);
  if($("orbitBoxPanel"))initOrbitBox(r.id);
  if($("edgeWalkPanel"))initEdgeWalk(r.id);
  if($("orbitAuditPanel"))initOrbitAudit(r.id);
  if($("grayLiftPanel"))initGrayLift(r.id);
  if($("satNetPanel"))initSatNet(r.id);
  if($("tourLinesPanel"))initTourLines(r.id);
  if($("twoMatchPanel"))initTwoMatch(r.id);
  if($("delayedPanel"))initDelayed(r.id);
  if($("splitSevenPanel"))initSplitSeven(r.id);
  if($("sixMapPanel"))initSixMap(r.id);
  if($("shortPlanePanel"))initShortPlane(r.id);
  if($("bandsPanel"))initBands(r.id);
  if($("twinPanel"))initTwin(r.id);
  if($("squarePanel"))initSquare(r.id);
  if($("allTenPanel"))initAllTen(r.id);
  if($("insidePanel"))initInside(r.id);
  if($("latticePanel"))initLattice(r.id);
  if($("axmatchPanel"))initAxmatch(r.id);
  if($("axcrossPanel"))initAxcross(r.id);
  if($("totalPanel"))initTotal(r.id);
  if($("vizingPanel"))initVizing(r.id);
  if($("edgePen"))initEdgePen(r.id);
  if($("diagonalPanel"))initDiagonals(r.id);
  if($("chromaPanel"))initChromaPanel(r.id);
  if($("kempePanel"))initKempe();
  if($("monotonePanel"))initMonotone(r.id);
  if($("colorPanel"))initColors(r.id);
  if($("hajosPanel"))initHajos();
  if($("pairSelect"))(marriageIds.has(r.id)?initStable:initJobs)(r.id);
  else if($("salesPanel"))initSales(r.id);
  else if($("assignPanel"))initAssignment(r.id);
  if($("matchPanel"))initMatch(r.id);
  if($("descentPanel"))initDescent(descentViews[r.id]);
  if($("levelPanel"))initLevels();
  if($("tilePanel"))initTiles(r.id);
  if($("postPanel"))(undirectedMailViews.has(r.id)?initUndirectedPost:initPost)(r.id);
  if($("pricePanel"))initPrices(r.id);
  if($("sequencePanel"))initSequence(r.id);
  if($("labelPanel"))initLabels(r.id);
  if($("fanPanel"))initFan(r.id);
  if($("cubePanel"))initCube();
  if($("parameterPanel"))initParameters(r.id);
  if($("shortcutPanel"))initShortcut();
  if($("separatorPanel"))initSeparator(r.id);
  if($("shrinkPanel"))initContraction();
  if($("gridPanel"))initGrid(gridViews[r.id],r.id);
  if($("facePanel"))initFaces();
  if($("circuitPanel"))initCircuit(r.id);
  if($("routePanel"))initRoute(routeModes[r.id],r.id);
  if($("puzzlePanel"))initPuzzle(puzzleModes[r.id]);
  if($("mstPanel"))initMst(mstModes[r.id]);
  if($("countPanel"))initCounts(countModes[r.id]);
  if($("vectorPanel"))initVectors(r.id);
  if($("treePanel"))initTree(treeModes[r.id]);
  if(powerModes[r.id])initPowers(powerModes[r.id]);
  else if(matrixModes[r.id])initMatrices(matrixModes[r.id]);
  if($("tourPanel"))initTours(r.id==="text-1.8-petersen"?2:r.id==="text-1.8-maximal"?1:0);
  if($("viewChoice")){
    $("viewChoice").onchange=e=>showView(+e.target.value);
    showView(0);
  }
  $("readPage").onclick=()=>pdfURL?openPdf():$("pdf").click();
  $("main").scrollTop=0;
  if(pdfURL)pdfLocation();
}
function setHash(r,replace){
  if(!r)return;
  try{history[replace?"replaceState":"pushState"](null,"","#"+r.id)}catch{location.hash=r.id}
}
function select(r,replace=false,write=true){
  if(!r)return;
  selected=r;
  if(write)setHash(r,replace);
  $("layout").classList.remove("browse");
  const old=$("results").querySelector(".active");
  if(old){old.classList.remove("active");old.removeAttribute("aria-current")}
  const a=$("results").querySelector('a[href="#'+r.id+'"]');
  if(a){a.classList.add("active");a.setAttribute("aria-current","true")}
  centerItem();renderDetail();
}
function resetFilters() {
  for(const id of ["q","sec","kind","state"])$(id).value="";
}
function filter() {
  const terms=$("q").value.trim().split(/\s+/).map(norm), kind=$("kind").value, s=$("sec").value, st=$("state").value;
  filtered=all.filter(r=>(!s||chapter(r)===s||r.section===s)&&(!kind||r.kind===kind)&&
    (!st||(st==="code"?r.declarations:r.state===st))&&terms.every(t=>corpus.get(r).includes(t)));
  if(!filtered.includes(selected) && filtered.length){selected=filtered[0];setHash(selected,true)}
  renderList();$("results").scrollTop=0;centerItem();renderDetail();
}
function move(dir) {
  const i=filtered.indexOf(selected);
  if(i>=0) select(filtered[i+dir]);
}
function navigate() {
  const r=index.get(location.hash.slice(1))||index.get("thm-1.3.2");
  if(!filtered.includes(r)){resetFilters();filtered=all;renderList()}
  select(r,false,false);
}
function message(s){
  clearTimeout(timer);$("toast").textContent=s;$("toast").hidden=false;
  timer=setTimeout(()=>$("toast").hidden=true,2400);
}
async function copy(text){
  try{await navigator.clipboard.writeText(text);message("已复制")}
  catch{window.prompt("复制以下内容",text)}
}
function openPdf(){
  $("layout").classList.remove("browse");$("layout").classList.add("pdf");
  $("finder").hidden=true;$("viewer").hidden=false;pdfLocation();
}
function closePdf(){
  $("viewer").hidden=true;$("finder").hidden=false;$("layout").classList.remove("pdf");centerItem();
}
$("pdf").onchange=ev=>{
  const f=ev.target.files[0];if(!f)return;
  if(pdfURL)URL.revokeObjectURL(pdfURL);
  pdfURL=URL.createObjectURL(f);openPdf();ev.target.value="";
};
$("pick").onclick=()=>$("pdf").click();
$("closePdf").onclick=closePdf;
$("results").onclick=e=>{
  const a=e.target.closest(".item");
  if(a&&!e.ctrlKey&&!e.metaKey&&!e.shiftKey){
    e.preventDefault();select(index.get(a.hash.slice(1)));
  }
};
$("logo").onclick=e=>{e.preventDefault();setHash(index.get("ex-1.1.3"));navigate()};
$("detail").onclick=e=>{if(e.target.dataset.code)copy(db.declarations[e.target.dataset.code].source)};
$("prev").onclick=()=>move(-1);
$("next").onclick=()=>move(1);
$("share").onclick=()=>copy(location.href.split("#")[0]+"#"+selected.id);
$("clear").onclick=()=>{resetFilters();filter()};
$("q").oninput=filter;
$("q").onkeydown=e=>{if(e.key==="Enter"&&filtered.length)select(filtered[0])};
for(const id of ["sec","kind","state"])$(id).onchange=filter;
$("mobileIndex").onclick=()=>{$("layout").classList.add("browse");centerItem()};
$("progress").onclick=()=>$("info").showModal();
$("dismiss").onclick=()=>$("info").close();
$("download").href=URL.createObjectURL(new Blob([$("data").textContent],{type:"application/json"}));
$("numbers").innerHTML='<div class="between">全书目录<b>'+all.length+' 条</b></div>'+
  Object.entries(states).map(([k,label])=>{
    const n=all.filter(r=>r.state===k).length;
    return n?'<div class="between">'+label+'<b>'+n+'</b></div>':"";
  }).join("")+'<div class="between">关联的 Lean 声明（去重）<b>'+Object.keys(db.declarations).length+'</b></div>';
$("foot").textContent=db.toolchain.split(":")[1].replace("v","Lean ")+" · "+Object.keys(db.declarations).length+" 个关联声明";
$("version").textContent=db.rev==="local"?"本地构建":"提交 "+db.rev.slice(0,8)+" ↗";
$("version").href=repo+"/tree/"+rev;
window.addEventListener("hashchange",navigate);
window.addEventListener("popstate",navigate);
window.addEventListener("keydown",e=>{
  if(e.defaultPrevented||$("info").open)return;
  if(e.key==="Escape" && $("layout").classList.contains("browse")) {
    if(!filtered.length){resetFilters();filter()}
    $("layout").classList.remove("browse");
  }
  if(e.target.matches("input,select")||e.metaKey||e.ctrlKey||e.altKey)return;
  if(e.key==="/"){e.preventDefault();closePdf();if(mobile())$("mobileIndex").click();$("q").focus()}
  if(e.key==="ArrowRight")move(1);
  if(e.key==="ArrowLeft")move(-1);
});
renderList();renderDetail();centerItem();
