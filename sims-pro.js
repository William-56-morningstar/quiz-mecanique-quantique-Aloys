/*! sims-pro.js · Simulateurs quantiques avancés pour Aloys Quizz PHY321
   À charger APRÈS le script principal :  <script src="sims-pro.js"></script>
   Remplace SIM.bloch / circ / mz / sg / bell, ajoute un « Laboratoire » sur l’accueil. */
(function(){
"use strict";
var G=typeof window!=="undefined"?window:globalThis,D=typeof document!=="undefined"?document:null;
var PI=Math.PI,R2=Math.SQRT1_2,DEG=PI/180;
G.SIM=G.SIM||{};var SIM=G.SIM;

/* ================= utilitaires ================= */
function fx(x,n){n=n==null?3:n;if(Math.abs(x)<Math.pow(10,-n)/2)x=0;return x.toFixed(n).replace(".",",")}
function H2(p){return p<=1e-12||p>=1-1e-12?0:-(p*Math.log(p)+(1-p)*Math.log(1-p))/Math.LN2}
function cl(x,a,b){return Math.max(a,Math.min(b,x))}
function rd(a,b){return'<div><span>'+a+'</span><b>'+b+'</b></div>'}
function rb(a,p,col){return'<div><span>'+a+'</span><b>'+fx(p*100,1)+' %</b><span class="pb"><i style="width:'+cl(p*100,0,100)+'%'+(col?';background:'+col:'')+'"></i></span></div>'}
function sl(l,k,mn,mx,v,st){return'<label>'+l+'<input type="range" data-s="'+k+'" min="'+mn+'" max="'+mx+'" step="'+(st||1)+'" value="'+v+'"><span data-v="'+k+'"></span></label>'}
function bt(a,l,c){return'<button type="button" class="b'+(c?' '+c:'')+'" '+a+'>'+l+'</button>'}
function css(n){return getComputedStyle(D.documentElement).getPropertyValue(n).trim()}
function hd(c,w,h){var d=Math.min(2,G.devicePixelRatio||1);c.width=Math.round(w*d);c.height=Math.round(h*d);var x=c.getContext("2d");x.setTransform(d,0,0,d,0,0);return x}
function pick(p){var u=Math.random(),k=0;for(;k<p.length-1;k++){u-=p[k];if(u<=0)break}return k}
function Q$(el,k){return el.querySelector('[data-s="'+k+'"]')}
function V$(el,k){return+Q$(el,k).value}
function T$(el,k,t){var e=el.querySelector('[data-v="'+k+'"]');if(e)e.textContent=t}
function ln(c,x1,y1,x2,y2){c.beginPath();c.moveTo(x1,y1);c.lineTo(x2,y2);c.stroke()}
function bits(i,n){var s=i.toString(2);while(s.length<n)s="0"+s;return s}
function wrap(x){return((x+PI)%(2*PI)+2*PI)%(2*PI)-PI}

/* ================= moteur quantique (vecteur d’état complexe) ================= */
var QE={};
var U={H:[R2,0,R2,0,R2,0,-R2,0],X:[0,0,1,0,1,0,0,0],Y:[0,0,0,-1,0,1,0,0],Z:[1,0,0,0,0,0,-1,0],
 S:[1,0,0,0,0,0,0,1],T:[1,0,0,0,0,0,R2,R2]};
QE.U=U;
/* qubit 0 = bit de poids fort (Alice) */
QE.basis=function(n,i){var N=1<<n,s={n:n,re:new Float64Array(N),im:new Float64Array(N)};s.re[i]=1;return s};
QE.ap1=function(s,k,u,c){var n=s.n,N=1<<n,m=1<<(n-1-k),cm=c==null?0:1<<(n-1-c),re=s.re,im=s.im;
 for(var i=0;i<N;i++){if(i&m)continue;if(cm&&!(i&cm))continue;var j=i|m,xr=re[i],xi=im[i],yr=re[j],yi=im[j];
  re[i]=u[0]*xr-u[1]*xi+u[2]*yr-u[3]*yi;im[i]=u[0]*xi+u[1]*xr+u[2]*yi+u[3]*yr;
  re[j]=u[4]*xr-u[5]*xi+u[6]*yr-u[7]*yi;im[j]=u[4]*xi+u[5]*xr+u[6]*yi+u[7]*yr}};
QE.cz=function(s,a,b){var n=s.n,ma=1<<(n-1-a),mb=1<<(n-1-b);for(var i=0;i<(1<<n);i++)if((i&ma)&&(i&mb)){s.re[i]=-s.re[i];s.im[i]=-s.im[i]}};
QE.sw=function(s,a,b){var n=s.n,ma=1<<(n-1-a),mb=1<<(n-1-b);for(var i=0;i<(1<<n);i++)if((i&ma)&&!(i&mb)){var j=(i^ma)|mb,r=s.re[i],q=s.im[i];s.re[i]=s.re[j];s.im[i]=s.im[j];s.re[j]=r;s.im[j]=q}};
QE.probs=function(s){var p=[];for(var i=0;i<(1<<s.n);i++)p.push(s.re[i]*s.re[i]+s.im[i]*s.im[i]);return p};
QE.bloch=function(s,k){var n=s.n,m=1<<(n-1-k),r00=0,r11=0,c=0,d=0;
 for(var i=0;i<(1<<n);i++){if(i&m)continue;var j=i|m;
  r00+=s.re[i]*s.re[i]+s.im[i]*s.im[i];r11+=s.re[j]*s.re[j]+s.im[j]*s.im[j];
  c+=s.re[i]*s.re[j]+s.im[i]*s.im[j];d+=s.im[i]*s.re[j]-s.re[i]*s.im[j]}
 return[2*c,-2*d,r00-r11]};
QE.measure=function(s,k){var n=s.n,N=1<<n,m=1<<(n-1-k),p1=0,i;
 for(i=0;i<N;i++)if(i&m)p1+=s.re[i]*s.re[i]+s.im[i]*s.im[i];
 var o=Math.random()<p1?1:0,nr=Math.sqrt(Math.max(1e-300,o?p1:1-p1)),t={n:n,re:new Float64Array(N),im:new Float64Array(N)};
 for(i=0;i<N;i++)if(((i&m)?1:0)===o){t.re[i]=s.re[i]/nr;t.im[i]=s.im[i]/nr}
 return{out:o,state:t}};

/* ================= Mach-Zehnder : probabilités ================= */
/* R1, R2 : réflectivités des lames ; D : distinguabilité du chemin (0 = aucune info, 1 = totale) */
function mzP(ph,R1,R2_,D){var g=Math.sqrt(Math.max(0,1-D*D)),c1=Math.sqrt(1-R1),s1=Math.sqrt(R1),c2=Math.sqrt(1-R2_),s2=Math.sqrt(R2_);
 return cl(s2*s2*c1*c1+c2*c2*s1*s1+2*g*s1*s2*c1*c2*Math.cos(ph),0,1)}

/* ================= Bell : matrices densité réelles 4×4 ================= */
var BV=[[1,0,0,1],[1,0,0,-1],[0,1,1,0],[0,1,-1,0]].map(function(v){return v.map(function(x){return x*R2})});
var BS=[[1,-1],[1,1],[-1,1],[-1,-1]]; /* E(a,b) = s·p·cos(a + σ·b) */
var I2=[[1,0],[0,1]];
function rho(k,p){var v=BV[k],M=[],i,j;for(i=0;i<4;i++){M[i]=[];for(j=0;j<4;j++)M[i][j]=p*v[i]*v[j]+(i===j?(1-p)/4:0)}return M}
function obs(a){return[[Math.cos(a),Math.sin(a)],[Math.sin(a),-Math.cos(a)]]}
function kr(A,B){var M=[],i,j;for(i=0;i<4;i++){M[i]=[];for(j=0;j<4;j++)M[i][j]=A[i>>1][j>>1]*B[i&1][j&1]}return M}
function trc(M,K){var s=0,i,j;for(i=0;i<4;i++)for(j=0;j<4;j++)s+=M[i][j]*K[j][i];return s}
function joint(r,a,b){var A=obs(a),B=obs(b),E=trc(r,kr(A,B)),EA=trc(r,kr(A,I2)),EB=trc(r,kr(I2,B));
 return{E:E,EA:EA,EB:EB,P:[(1+EA+EB+E)/4,(1+EA-EB-E)/4,(1-EA+EB-E)/4,(1-EA-EB+E)/4].map(function(x){return Math.max(0,x)})}}
function tri(x){return 1-2*Math.abs(wrap(x))/PI}

G.SIMPRO={QE:QE,mzP:mzP,joint:joint,rho:rho,BS:BS,H2:H2,tri:tri};

/* ================= 1. Sphère de Bloch ================= */
SIM.bloch=function(el){
 var b=[0,0,1],trail=[],hist=[],anim=[],seq=null,play=false,tsim=0,az=-.6,tl=.32,drag=null,raf=0,lastT=0,last="",cnt=[[0,0],[0,0],[0,0]],cvs,cv2;
 var GT={H:[[R2,0,R2],PI],X:[[1,0,0],PI],Y:[[0,1,0],PI],Z:[[0,0,1],PI],S:[[0,0,1],PI/2],Sd:[[0,0,1],-PI/2],T:[[0,0,1],PI/4],Td:[[0,0,1],-PI/4],SX:[[1,0,0],PI/2]};
 var GN={H:"H",X:"X",Y:"Y",Z:"Z",S:"S",Sd:"S†",T:"T",Td:"T†",SX:"√X"};
 var PRE=[[0,0,1],[0,0,-1],[1,0,0],[-1,0,0],[0,1,0],[0,0,0]],PN=["|0⟩","|1⟩","|+⟩","|−⟩","|+i⟩","I/2"];
 el.innerHTML='<div class="sh">Simulateur · sphère de Bloch<small>glisser pour tourner</small></div>'+
 '<canvas class="big" width="380" height="300"></canvas>'+
 '<h4>Préparer l’état</h4><div class="btns">'+PN.map(function(n,i){return bt('data-pre="'+i+'"',n)}).join("")+'</div>'+
 '<div class="ctl">'+sl("θ","t",0,180,0)+sl("φ","p",0,360,0)+sl("|b|","r",0,100,100)+'</div>'+
 '<h4>Portes · rotations de la sphère</h4><div class="btns">'+Object.keys(GN).map(function(g){return bt('data-g="'+g+'"',GN[g])}).join("")+'</div>'+
 '<div class="btns"><span class="tg">Rotation libre</span>'+["x","y","z"].map(function(a){return bt('data-ra="'+a+'"',"R"+a.toUpperCase()+"(α)")}).join("")+'</div><div class="ctl">'+sl("Angle α","ang",-180,180,90)+'</div>'+
 '<h4>Bruit · canaux quantiques</h4><div class="btns">'+bt('data-ch="dep"',"Dépolarisation")+bt('data-ch="phi"',"Déphasage")+bt('data-ch="amp"',"Amortissement")+'</div><div class="ctl">'+sl("Force","nz",0,100,30)+'</div>'+
 '<h4>Évolution temporelle · équations de Bloch</h4><div class="ctl">'+sl("Ω","O",0,8,3.1,.1)+sl("δ","d",-8,8,0,.1)+sl("1/T₁","g1",0,1,0,.01)+sl("1/T₂","g2",0,1,0,.01)+sl("Temps libre","tf",0,10,2,.1)+sl("Vitesse","rate",.25,3,1,.25)+'</div>'+
 '<div class="btns">'+bt('data-ev="play"',"▶ Lancer")+bt('data-ev="pi"',"Impulsion π")+bt('data-ev="pi2"',"Impulsion π/2")+bt('data-ev="ram"',"Ramsey")+bt('data-ev="rst"',"↺ |0⟩")+'</div>'+
 '<p class="tg" style="margin:4px 0">Ω, δ en rad/µs · temps en µs · 1/T en µs⁻¹ · équilibre : |0⟩ · Ramsey = π/2, temps libre (avec δ), π/2</p>'+
 '<canvas class="big" width="380" height="130"></canvas>'+
 '<h4>Mesure</h4><div class="btns"><span class="tg">1 tir (effondrement)</span>'+["X","Y","Z"].map(function(a,i){return bt('data-m="'+i+'"',a)}).join("")+'</div>'+
 '<div class="btns"><span class="tg">×1 000 tirs (sans perturber)</span>'+["X","Y","Z"].map(function(a,i){return bt('data-mm="'+i+'"',a)}).join("")+'</div><div class="ro"></div>';
 cvs=el.querySelectorAll("canvas")[0];cv2=el.querySelectorAll("canvas")[1];
 var v=function(k){return V$(el,k)};
 function rot(w,n,a){var c=Math.cos(a),s=Math.sin(a),d=n[0]*w[0]+n[1]*w[1]+n[2]*w[2],
  x=[n[1]*w[2]-n[2]*w[1],n[2]*w[0]-n[0]*w[2],n[0]*w[1]-n[1]*w[0]];
  return[w[0]*c+x[0]*s+n[0]*d*(1-c),w[1]*c+x[1]*s+n[1]*d*(1-c),w[2]*c+x[2]*s+n[2]*d*(1-c)]}
 function lab(){var g1=v("g1"),g2=Math.max(v("g2"),g1/2);
  T$(el,"t",v("t")+"°");T$(el,"p",v("p")+"°");T$(el,"r",fx(v("r")/100,2));T$(el,"ang",v("ang")+"°");T$(el,"nz",v("nz")+" %");
  T$(el,"O",fx(v("O"),1));T$(el,"d",fx(v("d"),1));T$(el,"g1",g1?fx(1/g1,0)+" µs":"∞");T$(el,"g2",g2?fx(1/g2,1)+" µs":"∞");
  T$(el,"tf",fx(v("tf"),1)+" µs");T$(el,"rate","×"+fx(v("rate"),2))}
 function fromS(){var t=v("t")*DEG,p=v("p")*DEG,r=v("r")/100;b=[r*Math.sin(t)*Math.cos(p),r*Math.sin(t)*Math.sin(p),r*Math.cos(t)]}
 function toS(){var r=Math.min(1,Math.hypot(b[0],b[1],b[2]));
  if(r>1e-9){Q$(el,"t").value=Math.round(Math.acos(cl(b[2]/r,-1,1))/DEG);Q$(el,"p").value=Math.round(((Math.atan2(b[1],b[0])/DEG)+360)%360)}
  Q$(el,"r").value=Math.round(r*100);lab()}
 function clearC(){cnt=[[0,0],[0,0],[0,0]];last=""}
 function chan(k){var p=v("nz")/100,x=b[0],y=b[1],z=b[2];
  if(k==="dep")b=[x*(1-p),y*(1-p),z*(1-p)];else if(k==="phi")b=[x*(1-p),y*(1-p),z];else b=[x*Math.sqrt(1-p),y*Math.sqrt(1-p),z*(1-p)+p]}
 function integ(h,O,d){var g1=v("g1"),g2=Math.max(v("g2"),g1/2),n=Math.max(1,Math.ceil(h/.004)),s=h/n,i;
  function f(w){return[-d*w[1]-g2*w[0],d*w[0]-O*w[2]-g2*w[1],O*w[1]-g1*(w[2]-1)]}
  function ad(w,k,c){return[w[0]+k[0]*c,w[1]+k[1]*c,w[2]+k[2]*c]}
  for(i=0;i<n;i++){var k1=f(b),k2=f(ad(b,k1,s/2)),k3=f(ad(b,k2,s/2)),k4=f(ad(b,k3,s));
   b=[b[0]+s/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]),b[1]+s/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]),b[2]+s/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2])]}
  tsim+=h;hist.push([tsim,(1-b[2])/2,Math.hypot(b[0],b[1],b[2])]);if(hist.length>4000)hist.splice(0,1000);
  trail.push(b.slice());if(trail.length>350)trail.shift()}
 function playBtn(){el.querySelector('[data-ev="play"]').textContent=play?"⏸ Pause":"▶ Lancer"}
 function kick(){if(!raf&&el.isConnected){lastT=performance.now();raf=requestAnimationFrame(frame)}}
 function frame(ts){raf=0;if(!el.isConnected)return;var dt=Math.min(.05,(ts-lastT)/1000||.016),busy=false;lastT=ts;
  if(anim.length){var a=anim[0],st=a.tot*dt/.5;if(Math.abs(st)>Math.abs(a.rem))st=a.rem;b=rot(b,a.n,st);a.rem-=st;
   trail.push(b.slice());if(trail.length>350)trail.shift();if(Math.abs(a.rem)<1e-6)anim.shift();busy=true;toS()}
  if(seq){var T=dt*v("rate"),sg=seq[0],h=Math.min(T,sg.t-sg.el);integ(h,sg.O,sg.d);sg.el+=h;if(sg.t-sg.el<1e-9)seq.shift();if(!seq.length){seq=null;play=false;playBtn()}busy=true;toS()}
  else if(play){integ(dt*v("rate"),v("O"),v("d"));busy=true;toS()}
  refresh();if(busy)kick()}
 function proj(x,y,z){var x1=x*Math.cos(az)-y*Math.sin(az),y1=x*Math.sin(az)+y*Math.cos(az);return[190+112*x1,152-112*(z*Math.cos(tl)+y1*Math.sin(tl)),y1*Math.cos(tl)-z*Math.sin(tl)]}
 function draw(){var c=hd(cvs,380,300),cx=190,cy=152,R=112,i,P=proj;
  var g=c.createRadialGradient(cx-34,cy-44,8,cx,cy,R);g.addColorStop(0,css("--soft"));g.addColorStop(1,css("--bg"));
  c.beginPath();c.arc(cx,cy,R,0,7);c.fillStyle=g;c.fill();c.lineWidth=1.4;c.strokeStyle=css("--mut");c.setLineDash([]);c.stroke();
  c.lineWidth=1;c.globalAlpha=.6;
  function ring(f){var pr=f(0),p;for(var q=1;q<=72;q++){p=f(q/72*2*PI);c.setLineDash((p[2]+pr[2])/2>0?[2,4]:[]);ln(c,pr[0],pr[1],p[0],p[1]);pr=p}c.setLineDash([])}
  ring(function(t){return P(Math.cos(t),Math.sin(t),0)});ring(function(t){return P(Math.cos(t),0,Math.sin(t))});ring(function(t){return P(0,Math.cos(t),Math.sin(t))});
  var AX=[[1,0,0,"|+⟩"],[-1,0,0,"|−⟩"],[0,1,0,"|+i⟩"],[0,-1,0,"|−i⟩"],[0,0,1,"|0⟩"],[0,0,-1,"|1⟩"]],o=P(0,0,0);
  AX.forEach(function(a){var p=P(a[0]*1.1,a[1]*1.1,a[2]*1.1);ln(c,o[0],o[1],p[0],p[1])});
  c.globalAlpha=1;c.font="600 12px sans-serif";c.textAlign="center";c.fillStyle=css("--ink");
  AX.forEach(function(a){var p=P(a[0]*1.28,a[1]*1.28,a[2]*1.28);c.fillText(a[3],p[0],p[1]+4)});
  c.lineWidth=2;c.strokeStyle=css("--acc2");
  for(i=1;i<trail.length;i++){var u=P(trail[i-1][0],trail[i-1][1],trail[i-1][2]),w=P(trail[i][0],trail[i][1],trail[i][2]);c.globalAlpha=.1+.8*i/trail.length;ln(c,u[0],u[1],w[0],w[1])}
  c.globalAlpha=1;
  var s=P(b[0],b[1],0),p=P(b[0],b[1],b[2]),r=Math.hypot(b[0],b[1],b[2]);
  c.setLineDash([3,3]);c.strokeStyle=css("--acc2");c.lineWidth=1;c.beginPath();c.moveTo(s[0],s[1]);c.lineTo(p[0],p[1]);c.moveTo(o[0],o[1]);c.lineTo(s[0],s[1]);c.stroke();c.setLineDash([]);
  var col=r>.999?css("--acc2"):"#f59e0b";c.strokeStyle=col;c.fillStyle=col;c.lineWidth=3;ln(c,o[0],o[1],p[0],p[1]);
  var dx=p[0]-o[0],dy=p[1]-o[1],L=Math.hypot(dx,dy);
  if(L>8){dx/=L;dy/=L;c.beginPath();c.moveTo(p[0],p[1]);c.lineTo(p[0]-10*dx+4*dy,p[1]-10*dy-4*dx);c.lineTo(p[0]-10*dx-4*dy,p[1]-10*dy+4*dx);c.fill()}
  c.beginPath();c.arc(p[0],p[1],4.5,0,7);c.fill();c.beginPath();c.arc(o[0],o[1],3,0,7);c.fillStyle=css("--ink");c.fill()}
 function draw2(){var W=380,H=130,c=hd(cv2,W,H),L=34,Rr=W-10,T=10,B=H-24,t1=Math.max(8,tsim),t0=t1-8;
  function X(t){return L+(t-t0)/8*(Rr-L)}function Y(p){return T+(1-p)*(B-T)}
  c.font="10px sans-serif";c.fillStyle=css("--mut");c.strokeStyle=css("--line");c.lineWidth=1;c.textAlign="right";
  [0,.5,1].forEach(function(p){ln(c,L,Y(p),Rr,Y(p));c.fillText(fx(p,1),L-5,Y(p)+3)});
  c.textAlign="center";for(var t=Math.ceil(t0);t<=t1;t++){ln(c,X(t),T,X(t),B);c.fillText(t+"",X(t),H-10)}
  c.fillText("t (µs)",(L+Rr)/2,H-1);
  function ser(ix,col,dash){c.strokeStyle=col;c.lineWidth=2;c.setLineDash(dash||[]);c.beginPath();var f=true;
   for(var i=0;i<hist.length;i++){var h=hist[i];if(h[0]<t0-.1)continue;var x=X(h[0]),y=Y(h[ix]);if(f){c.moveTo(x,y);f=false}else c.lineTo(x,y)}c.stroke();c.setLineDash([])}
  ser(1,css("--acc2"));ser(2,"#f59e0b",[4,3]);
  c.textAlign="left";c.fillStyle=css("--acc2");c.fillText("P(|1⟩)",L+4,T+10);c.fillStyle="#f59e0b";c.fillText("|b|",L+50,T+10)}
 function ro(){var r=Math.min(1,Math.hypot(b[0],b[1],b[2])),P=function(i){return(1+b[i])/2},ax="XYZ",h;
  h=rd("Temps simulé",fx(tsim,2)+" µs")+rd("Vecteur de Bloch","("+fx(b[0],2)+" ; "+fx(b[1],2)+" ; "+fx(b[2],2)+")")+
  rd("ρ₀₀ · ρ₀₁",fx(P(2),3)+" · "+fx(b[0]/2,3)+(b[1]>=0?" − ":" + ")+fx(Math.abs(b[1])/2,3)+" i")+
  rd("|b| · pureté Tr(ρ²)",fx(r,3)+" · "+fx((1+r*r)/2,3))+rd("Valeurs propres de ρ",fx((1+r)/2,3)+" ; "+fx((1-r)/2,3))+
  rd("Entropie S(ρ)",fx(H2((1+r)/2),3)+" bit")+rd("Nature",r>.999?"état pur (surface)":r<.001?"maximalement mixte (centre)":"mélange (intérieur)");
  for(var i=0;i<3;i++){var n=cnt[i][0]+cnt[i][1];
   h+='<div><span>P(+1) '+ax[i]+(n?' · mesuré '+fx(100*cnt[i][0]/n,1)+' % (n='+n+')':'')+'</span><b>'+fx(100*P(i),1)+' %</b><span class="pb"><i style="width:'+cl(100*P(i),0,100)+'%"></i></span></div>'}
  if(last)h+='<div class="m">'+last+'</div>';
  el.querySelector(".ro").innerHTML=h}
 function refresh(){draw();draw2();ro()}
 el.addEventListener("input",function(e){var k=e.target.dataset.s;if(!k)return;lab();if(k==="t"||k==="p"||k==="r"){fromS();trail=[];clearC();refresh()}});
 el.addEventListener("click",function(e){var t=e.target.closest(".b");if(!t||!el.contains(t))return;var d=t.dataset;
  if(d.pre!=null){b=PRE[+d.pre].slice();trail=[];anim=[];clearC();toS()}
  else if(d.g){anim.push({n:GT[d.g][0],tot:GT[d.g][1],rem:GT[d.g][1]});clearC();kick()}
  else if(d.ra){var n=[0,0,0],a=v("ang")*DEG;n[{x:0,y:1,z:2}[d.ra]]=1;anim.push({n:n,tot:a,rem:a});clearC();kick()}
  else if(d.ch){chan(d.ch);trail=[];clearC();toS()}
  else if(d.ev){var O=v("O"),dl=v("d"),ev=d.ev;
   if(ev==="play"){play=!play;seq=null;if(play)clearC();playBtn();kick()}
   else if(ev==="rst"){b=[0,0,1];trail=[];hist=[];tsim=0;seq=null;play=false;anim=[];clearC();playBtn();toS()}
   else if(O>0){clearC();play=false;
    if(ev==="pi")seq=[{O:O,d:0,t:PI/O,el:0}];
    else if(ev==="pi2")seq=[{O:O,d:0,t:PI/2/O,el:0}];
    else seq=[{O:O,d:0,t:PI/2/O,el:0},{O:0,d:dl,t:Math.max(.01,v("tf")),el:0},{O:O,d:0,t:PI/2/O,el:0}];
    playBtn();kick()}}
  else if(d.m!=null){var i=+d.m,pp=(1+b[i])/2,plus=Math.random()<pp,nb=[0,0,0];cnt[i][plus?0:1]++;nb[i]=plus?1:-1;b=nb;trail=[];
   last="Mesure "+"XYZ"[i]+" → "+(plus?"+1":"−1")+" (probabilité "+fx(100*(plus?pp:1-pp),1)+" %) : l’état s’effondre sur "+"XYZ"[i]+(plus?"+":"−")+".";toS()}
  else if(d.mm!=null){var q=+d.mm,p2=(1+b[q])/2,kk=0,j;for(j=0;j<1000;j++)if(Math.random()<p2)kk++;cnt[q][0]+=kk;cnt[q][1]+=1000-kk;
   last="1 000 mesures "+"XYZ"[q]+" : "+kk+" × (+1), "+(1000-kk)+" × (−1). L’état n’est pas modifié (copies identiques).";}
  refresh()});
 cvs.addEventListener("pointerdown",function(e){drag=[e.clientX,e.clientY];cvs.setPointerCapture(e.pointerId);cvs.style.cursor="grabbing"});
 cvs.addEventListener("pointermove",function(e){if(!drag)return;az+=(e.clientX-drag[0])*.012;tl=cl(tl+(e.clientY-drag[1])*.012,-1.3,1.3);drag=[e.clientX,e.clientY];draw()});
 cvs.addEventListener("pointerup",function(){drag=null;cvs.style.cursor="grab"});
 toS();refresh()};

/* ================= 2. Circuit à 2–3 qubits ================= */
SIM.circ=function(el){
 var n=2,ops=[],inp=0,step=null,coll=null,meas="";
 el.innerHTML='<div class="sh">Simulateur · circuit quantique<small>q₀ = Alice (bit de poids fort)</small></div>'+
 '<div class="btns"><span class="tg">Qubits</span>'+bt('data-n="2"',"2")+bt('data-n="3"',"3")+'<span class="tg">Entrée</span><select data-in></select></div>'+
 '<div class="btns"><span class="tg">Préréglages</span>'+bt('data-pr="bell"',"Bell")+bt('data-pr="ghz"',"GHZ (3)")+bt('data-pr="uni"',"Uniforme")+bt('data-pr="unb"',"Démêler")+bt('data-pr="swap"',"SWAP")+'</div>'+
 '<div class="btns"><span class="tg">Cible</span><select data-t></select><span class="tg">Contrôle / 2ᵉ qubit</span><select data-c></select></div>'+
 '<div class="btns">'+["H","X","Y","Z","S","T"].map(function(g){return bt('data-g="'+g+'"',g)}).join("")+bt('data-g="CX"',"CNOT")+bt('data-g="CZ"',"CZ")+bt('data-g="SW"',"SWAP")+bt('data-u="1"',"↶ Annuler")+bt('data-clr="1"',"Vider")+'</div>'+
 '<div class="scr"><svg class="cd"></svg></div><p class="tg" style="margin:2px 0">Touchez une porte du circuit pour la retirer.</p>'+
 '<div class="ctl">'+sl("Étape","st",0,0,0)+'</div>'+
 '<div class="btns"><span class="tg">Mesure</span>'+bt('data-m1="1"',"1 tir sur la cible (effondrement)")+bt('data-mN="1"',"×1 000 tirs")+bt('data-mr="1"',"Annuler la mesure")+'</div><div class="ro"></div>';
 var sT=el.querySelector("[data-t]"),sC=el.querySelector("[data-c]"),sI=el.querySelector("[data-in]"),svg=el.querySelector("svg"),rg=Q$(el,"st");
 function fill(){var o="",i,t=sT.value||0,c=sC.value||1;for(i=0;i<n;i++)o+='<option value="'+i+'">q'+i+'</option>';
  sT.innerHTML=o;sC.innerHTML=o;sT.value=Math.min(+t,n-1);sC.value=Math.min(+c,n-1);if(sC.value===sT.value)sC.value=(+sT.value+1)%n;
  o="";for(i=0;i<(1<<n);i++)o+='<option value="'+i+'">|'+bits(i,n)+'⟩</option>';sI.innerHTML=o;sI.value=Math.min(inp,(1<<n)-1)}
 function run(s,o){if(o.g==="CX")QE.ap1(s,o.t,U.X,o.c);else if(o.g==="CZ")QE.cz(s,o.c,o.t);else if(o.g==="SW")QE.sw(s,o.c,o.t);else QE.ap1(s,o.t,U[o.g])}
 function cur(){var k=step==null?ops.length:Math.min(step,ops.length),s=QE.basis(n,inp);for(var i=0;i<k;i++)run(s,ops[i]);return s}
 function pretty(m){return Math.abs(m-1)<1e-6?"":Math.abs(m-R2)<1e-6?"1/√2 ":Math.abs(m-.5)<1e-6?"½ ":Math.abs(m-R2/2)<1e-6?"1/(2√2) ":fx(m,3)+" "}
 function cx(re,im){var m=Math.hypot(re,im);if(Math.abs(im)<1e-7)return[re<0?"−":"+",pretty(Math.abs(re))];if(Math.abs(re)<1e-7)return[im<0?"−":"+",pretty(Math.abs(im))+"i "];return["+","("+fx(re,2)+(im<0?" − ":" + ")+fx(Math.abs(im),2)+"i) "]}
 function ket(s){var t="",i;for(i=0;i<(1<<n);i++){var m=Math.hypot(s.re[i],s.im[i]);if(m<1e-6)continue;var c=cx(s.re[i],s.im[i]);
  t+=(t?" "+c[0]+" ":(c[0]==="−"?"−":""))+c[1]+"|"+bits(i,n)+"⟩"}return t||"0"}
 function diag(){var cols=Math.max(ops.length,4),w=74+cols*42,h=14+n*38,s="",k,i,yy=function(q){return 24+q*38},xx=function(i){return 78+i*42};
  var shown=step==null?ops.length:Math.min(step,ops.length);
  for(k=0;k<n;k++){s+='<path d="M52 '+yy(k)+'H'+(w-8)+'" style="stroke:var(--mut);stroke-width:1.4"/><text x="4" y="'+(yy(k)+4)+'" style="fill:var(--ink);font:600 11px sans-serif">q'+k+' |'+((inp>>(n-1-k))&1)+'⟩</text>'}
  ops.forEach(function(o,i){var x=xx(i),g='<g data-rm="'+i+'" style="cursor:pointer">',y1,y2;
   if(o.g==="CX"||o.g==="CZ"||o.g==="SW"){y1=yy(o.c);y2=yy(o.t);g+='<path d="M'+x+' '+y1+'V'+y2+'" style="stroke:var(--ink);stroke-width:1.6"/>';
    if(o.g==="SW"){[y1,y2].forEach(function(y){g+='<path d="M'+(x-6)+' '+(y-6)+'L'+(x+6)+' '+(y+6)+'M'+(x+6)+' '+(y-6)+'L'+(x-6)+' '+(y+6)+'" style="stroke:var(--ink);stroke-width:2"/>'})}
    else{g+='<circle cx="'+x+'" cy="'+y1+'" r="4.5" style="fill:var(--ink)"/>';
     if(o.g==="CZ")g+='<circle cx="'+x+'" cy="'+y2+'" r="4.5" style="fill:var(--ink)"/>';
     else g+='<circle cx="'+x+'" cy="'+y2+'" r="10" style="fill:var(--surf);stroke:var(--ink);stroke-width:1.6"/><path d="M'+(x-10)+' '+y2+'H'+(x+10)+'M'+x+' '+(y2-10)+'V'+(y2+10)+'" style="stroke:var(--ink);stroke-width:1.6"/>'}
    g+='<rect x="'+(x-16)+'" y="'+(Math.min(y1,y2)-14)+'" width="32" height="'+(Math.abs(y1-y2)+28)+'" fill="transparent"/>'}
   else{y1=yy(o.t);g+='<rect x="'+(x-15)+'" y="'+(y1-15)+'" width="30" height="30" rx="6" style="fill:var(--surf);stroke:var(--acc2);stroke-width:1.8"/><text x="'+x+'" y="'+(y1+5)+'" text-anchor="middle" style="fill:var(--ink);font:700 14px sans-serif">'+o.g+'</text>'}
   s+=g+'</g>'});
  if(shown<ops.length)s+='<path d="M'+(xx(shown)-21)+' 4V'+(h-4)+'" style="stroke:var(--bad);stroke-dasharray:4 3;stroke-width:1.6"/>';
  svg.setAttribute("viewBox","0 0 "+w+" "+h);svg.setAttribute("width",w);svg.setAttribute("height",h);svg.innerHTML=s}
 function render(){var s=coll||cur(),N=1<<n,P=QE.probs(s),h="",i,k;
  rg.max=ops.length;rg.value=step==null?ops.length:Math.min(step,ops.length);T$(el,"st",(step==null?ops.length:Math.min(step,ops.length))+" / "+ops.length);
  diag();
  h+='<div class="m" style="margin:0 0 6px"><b>'+(coll?"Après mesure : ":"|ψ⟩ = ")+ket(s)+'</b></div>';
  for(i=0;i<N;i++){var hue=((Math.atan2(s.im[i],s.re[i])/DEG)+360)%360,am=fx(s.re[i],3)+(s.im[i]<0?" − ":" + ")+fx(Math.abs(s.im[i]),3)+"i";
   h+='<div style="opacity:'+(P[i]<1e-9?.4:1)+'"><span><i class="dot" style="background:hsl('+hue.toFixed(0)+',70%,55%)"></i>|'+bits(i,n)+'⟩ · '+am+'</span><b>'+fx(P[i]*100,1)+' %</b><span class="pb"><i style="width:'+cl(P[i]*100,0,100)+'%;background:hsl('+hue.toFixed(0)+',70%,55%)"></i></span></div>'}
  h+='<div class="m">Couleur de la pastille = phase de l’amplitude (0° rouge, 120° vert, 240° bleu).</div>';
  var anyS=false;
  for(k=0;k<n;k++){var bv=QE.bloch(s,k),r=Math.min(1,Math.hypot(bv[0],bv[1],bv[2])),S=H2((1+r)/2);if(S>1e-6)anyS=true;
   h+=rd("q"+k+" · |b| = "+fx(r,2)+" · S = "+fx(S,2)+" bit","("+fx(bv[0],2)+" ; "+fx(bv[1],2)+" ; "+fx(bv[2],2)+")")}
  if(n===2){var dr=s.re[0]*s.re[3]-s.im[0]*s.im[3]-(s.re[1]*s.re[2]-s.im[1]*s.im[2]),di=s.re[0]*s.im[3]+s.im[0]*s.re[3]-(s.re[1]*s.im[2]+s.im[1]*s.re[2]),dm=Math.hypot(dr,di);
   h+=rd("|αδ − βγ|",fx(dm,3))+rd("Nature de l’état",dm<1e-6?"séparable (produit)":dm>.5-1e-6?"intriqué (maximalement)":"intriqué")}
  else h+=rd("Nature de l’état",anyS?"intriqué (au moins un qubit lié aux autres)":"produit complet");
  if(meas)h+='<div class="m">'+meas+'</div>';
  el.querySelector(".ro").innerHTML=h}
 function change(){step=null;coll=null;meas="";render()}
 function addOp(g){var t=+sT.value,c=+sC.value;if(g==="CX"||g==="CZ"||g==="SW"){if(c===t){c=(t+1)%n;sC.value=c}ops.push({g:g,t:t,c:c})}else ops.push({g:g,t:t});change()}
 function preset(k){coll=null;meas="";step=null;
  if(k==="bell"){n=2;inp=0;ops=[{g:"H",t:0},{g:"CX",t:1,c:0}]}
  else if(k==="ghz"){n=3;inp=0;ops=[{g:"H",t:0},{g:"CX",t:1,c:0},{g:"CX",t:2,c:1}]}
  else if(k==="uni"){inp=0;ops=[];for(var i=0;i<n;i++)ops.push({g:"H",t:i})}
  else if(k==="unb"){n=2;inp=0;ops=[{g:"H",t:0},{g:"CX",t:1,c:0},{g:"CX",t:1,c:0},{g:"H",t:0}]}
  else{n=2;inp=1;ops=[{g:"SW",t:1,c:0}]}
  fill();render()}
 el.addEventListener("click",function(e){var rm=e.target.closest("[data-rm]");if(rm&&el.contains(rm)){ops.splice(+rm.dataset.rm,1);change();return}
  var t=e.target.closest(".b");if(!t||!el.contains(t))return;var d=t.dataset;
  if(d.n){n=+d.n;ops=[];inp=0;fill();change()}
  else if(d.pr)preset(d.pr);
  else if(d.g)addOp(d.g);
  else if(d.u){ops.pop();change()}
  else if(d.clr){ops=[];change()}
  else if(d.m1){var r=QE.measure(coll||cur(),+sT.value);coll=r.state;meas="q"+sT.value+" mesuré → "+r.out+". Observez l’effet sur les autres qubits (corrélations des paires intriquées).";render()}
  else if(d.mN){var s=coll||cur(),P=QE.probs(s),c=P.map(function(){return 0}),i;for(i=0;i<1000;i++)c[pick(P)]++;
   meas="1 000 mesures (base de calcul) :<br>"+P.map(function(p,j){return(p>1e-9||c[j])?"|"+bits(j,n)+"⟩ : "+c[j]+" ("+fx(c[j]/10,1)+" %, théorie "+fx(p*100,1)+" %)":""}).filter(Boolean).join("<br>");render()}
  else if(d.mr){coll=null;meas="";render()}});
 el.addEventListener("change",function(e){if(e.target===sI){inp=+sI.value;change()}});
 el.addEventListener("input",function(e){if(e.target===rg){step=+rg.value;if(step>=ops.length)step=null;coll=null;meas="";render()}});
 fill();preset("bell")};

/* ================= 3. Mach-Zehnder ================= */
SIM.mz=function(el){
 var cnt=[0,0],scat=[],busy=false,v=function(k){return V$(el,k)};
 el.innerHTML='<div class="sh">Simulateur · Mach-Zehnder<small>amplitudes complexes + tirage de Born</small></div>'+
 '<svg viewBox="0 0 340 150" role="img" aria-label="Interféromètre de Mach-Zehnder"><g fill="none" stroke-linecap="round" style="stroke:var(--acc2)">'+
 '<path class="in" d="M14 120H60" style="stroke-width:3"/><path class="aA" d="M60 120H250V50"/><path class="aB" d="M60 120V50H250"/><path class="o1" d="M250 50H322"/><path class="o2" d="M250 50V18"/></g>'+
 '<g style="stroke:var(--mut);stroke-width:5;stroke-linecap:round"><path d="M244 126L256 114"/><path d="M54 56L66 44"/></g>'+
 '<g style="stroke:var(--ink);stroke-width:4;stroke-linecap:round"><path d="M50 130L70 110"/><path d="M240 60L260 40"/></g>'+
 '<rect x="136" y="44" width="30" height="12" rx="3" style="fill:var(--surf);stroke:var(--ink)"/><g class="spy" style="display:none"><rect x="134" y="108" width="34" height="24" rx="5" style="fill:var(--bad)"/><text x="151" y="125" text-anchor="middle" font-size="14" style="fill:#fff">👁</text></g>'+
 '<circle class="d1" cx="326" cy="50" r="9" style="fill:var(--acc2)"/><circle class="d2" cx="250" cy="11" r="9" style="fill:var(--acc2)"/>'+
 '<circle class="pa" r="5" style="fill:var(--ink);opacity:0"/><circle class="pb2" r="5" style="fill:var(--ink);opacity:0"/>'+
 '<g style="font:11px sans-serif" fill="currentColor"><text x="12" y="112">photon</text><text x="26" y="146">BS₁</text><text x="262" y="68">BS₂</text><text x="151" y="40" text-anchor="middle">φ</text><text x="270" y="16">D₂</text><text x="292" y="72">D₁</text><text x="104" y="144">voie basse</text></g></svg>'+
 '<div class="ctl">'+sl("Phase φ","f",0,360,0)+sl("Lame BS₁ (R)","r1",0,100,50)+sl("Lame BS₂ (R)","r2",0,100,50)+sl("Info chemin D","dd",0,100,0)+'</div>'+
 '<div class="btns">'+bt('data-f="0"',"φ = 0")+bt('data-f="90"',"φ = 90°")+bt('data-f="180"',"φ = 180°")+bt('data-d="0"',"Sans détecteur")+bt('data-d="50"',"Partiel")+bt('data-d="100"',"👁 Détecteur total")+'</div>'+
 '<div class="btns">'+bt('data-n="1"',"1 photon (animé)")+bt('data-n="500"',"×500")+bt('data-sw="1"',"Balayer φ")+bt('data-c="1"',"Effacer")+'</div>'+
 '<canvas class="big" width="380" height="190"></canvas><div class="ro"></div>';
 var cv=el.querySelector("canvas"),$=function(s){return el.querySelector(s)};
 function par(){return[v("f")*DEG,v("r1")/100,v("r2")/100,v("dd")/100]}
 function P1(ph){var p=par();return mzP(ph==null?p[0]:ph,p[1],p[2],p[3])}
 function binom(n,p){var k=0;for(var i=0;i<n;i++)if(Math.random()<p)k++;return k}
 function vis(){var p=par(),mx=0,mn=1,i;for(i=0;i<=360;i++){var q=mzP(i*DEG,p[1],p[2],p[3]);if(q>mx)mx=q;if(q<mn)mn=q}return mx+mn>0?(mx-mn)/(mx+mn):0}
 function plot(){var W=380,H=190,c=hd(cv,W,H),L=36,Rr=W-10,T=10,B=H-28,p=par(),i;
  function X(f){return L+f/360*(Rr-L)}function Y(q){return T+(1-q)*(B-T)}
  c.font="10px sans-serif";c.lineWidth=1;c.strokeStyle=css("--line");c.fillStyle=css("--mut");c.textAlign="right";
  [0,.25,.5,.75,1].forEach(function(q){ln(c,L,Y(q),Rr,Y(q));c.fillText(fx(q,2),L-5,Y(q)+3)});
  c.textAlign="center";[[0,"0"],[90,"π/2"],[180,"π"],[270,"3π/2"],[360,"2π"]].forEach(function(a){ln(c,X(a[0]),T,X(a[0]),B);c.fillText(a[1],X(a[0]),H-14)});
  c.fillText("φ",(L+Rr)/2,H-2);
  function cur(f,col,dash){c.strokeStyle=col;c.lineWidth=2;c.setLineDash(dash||[]);c.beginPath();for(i=0;i<=180;i++){var x=X(i*2),y=Y(f(i*2*DEG));if(i)c.lineTo(x,y);else c.moveTo(x,y)}c.stroke();c.setLineDash([])}
  cur(function(a){return mzP(a,p[1],p[2],p[3])},css("--acc2"));cur(function(a){return 1-mzP(a,p[1],p[2],p[3])},"#f59e0b",[5,3]);
  c.fillStyle=css("--ink");scat.forEach(function(s){c.beginPath();c.arc(X(s[0]),Y(s[1]),3,0,7);c.fill()});
  var f=v("f");c.strokeStyle=css("--bad");c.lineWidth=1.4;c.setLineDash([4,3]);ln(c,X(f),T,X(f),B);c.setLineDash([]);
  c.fillStyle=css("--acc2");c.beginPath();c.arc(X(f),Y(P1()),4.5,0,7);c.fill();c.fillStyle="#f59e0b";c.beginPath();c.arc(X(f),Y(1-P1()),4.5,0,7);c.fill();
  c.textAlign="left";c.fillStyle=css("--acc2");c.fillText("P(D₁)",L+4,T+10);c.fillStyle="#f59e0b";c.fillText("P(D₂)",L+46,T+10)}
 function upd(){var p=par(),q=P1(),n=cnt[0]+cnt[1],V=vis();
  T$(el,"f",v("f")+"°");T$(el,"r1",v("r1")+" %");T$(el,"r2",v("r2")+" %");T$(el,"dd",fx(v("dd")/100,2));
  $(".aA").style.strokeWidth=1.5+5*(1-p[1]);$(".aB").style.strokeWidth=1.5+5*p[1];$(".o1").style.strokeWidth=1.5+5*q;$(".o2").style.strokeWidth=1.5+5*(1-q);
  $(".d1").style.fillOpacity=.15+.85*q;$(".d2").style.fillOpacity=.15+.85*(1-q);$(".spy").style.display=p[3]>0?"":"none";$(".spy").style.opacity=.25+.75*p[3];
  var h=rb("P(D₁) théorie",q)+rb("P(D₂) théorie",1-q)+rd("Visibilité des franges V",fx(V,3))+rd("V² + D²",fx(V*V+p[3]*p[3],3)+" (≤ 1)")+
   rd("Interférences",p[3]<.01?"présentes (chemins indiscernables)":p[3]>.99?"détruites (chemin connu)":"partiellement brouillées");
  if(n)h+=rd("Photons envoyés",n)+rb("D₁ mesuré",cnt[0]/n)+rb("D₂ mesuré",cnt[1]/n);
  $(".ro").innerHTML=h;plot()}
 function flash(o){var d=$(o?".d1":".d2");d.style.fillOpacity=1;d.setAttribute("r",13);setTimeout(function(){d.setAttribute("r",9);upd()},220)}
 function fire(){if(busy)return;busy=true;var p=par(),q=P1(),arm=Math.random()<1-p[1]?0:1,out=Math.random()<q?1:0,t0=null,
   A=$(".pa"),B=$(".pb2"),pin=$(".in"),pa=$(".aA"),pb=$(".aB"),po=$(out?".o1":".o2");
  function at(path,f){var L=path.getTotalLength(),pt=path.getPointAtLength(cl(f,0,1)*L);return pt}
  function put(c,pt,op){c.setAttribute("cx",pt.x);c.setAttribute("cy",pt.y);c.style.opacity=op}
  function st(ts){if(!el.isConnected){busy=false;return}if(t0==null)t0=ts;var u=(ts-t0)/1300;
   if(u<.2){var pt=at(pin,u/.2);put(A,pt,1);put(B,pt,1)}
   else if(u<.7){var f=(u-.2)/.5,wave=p[3]<.5;put(A,at(pa,f),wave?.35+.65*(1-p[1]):(arm===0?1:.1));put(B,at(pb,f),wave?.35+.65*p[1]:(arm===1?1:.1))}
   else if(u<1){put(A,at(po,(u-.7)/.3),1);B.style.opacity=0}
   else{A.style.opacity=0;B.style.opacity=0;cnt[out?0:1]++;busy=false;flash(out);return}
   requestAnimationFrame(st)}
  requestAnimationFrame(st)}
 el.addEventListener("input",function(e){if(e.target.dataset.s){scat=[];upd()}});
 el.addEventListener("click",function(e){var t=e.target.closest(".b");if(!t||!el.contains(t))return;var d=t.dataset;
  if(d.f!=null){Q$(el,"f").value=d.f;scat=[]}
  else if(d.d!=null){Q$(el,"dd").value=d.d;scat=[]}
  else if(d.n==="1"){fire();return}
  else if(d.n){var k=binom(+d.n,P1());cnt[0]+=k;cnt[1]+=+d.n-k}
  else if(d.sw){scat=[];for(var f=0;f<=360;f+=15)scat.push([f,binom(200,P1(f*DEG))/200])}
  else if(d.c){cnt=[0,0];scat=[]}
  upd()});
 upd()};

/* ================= 4. Stern-Gerlach en cascade ================= */
SIM.sg=function(el){
 var th=0,st=[{on:true,a:0},{on:true,a:90},{on:true,a:0}],S,tot=0,v=function(k){return V$(el,k)};
 function reset(){S={inn:[0,0,0],pass:[0,0,0],blk:[0,0,0]};tot=0}reset();
 function axn(a){a=((a%360)+360)%360;return a===0?"z":a===90?"x":a===180?"−z":a===270?"−x":a+"°"}
 el.innerHTML='<div class="sh">Simulateur · Stern-Gerlach en cascade<small>atomes tirés un à un, états dans le plan xz</small></div>'+
 '<svg viewBox="0 0 340 130" role="img" aria-label="Cascade d’appareils de Stern-Gerlach"></svg>'+
 '<div class="btns"><span class="tg">État d’entrée</span>'+[["|+z⟩",0],["|−z⟩",180],["|+x⟩",90],["|−x⟩",270]].map(function(a){return bt('data-th="'+a[1]+'"',a[0])}).join("")+'</div>'+
 '<div class="ctl">'+sl("θ entrée","th",0,360,0)+sl("Axe SG₁","a0",0,360,0)+sl("Axe SG₂","a1",0,360,90)+sl("Axe SG₃","a2",0,360,0)+'</div>'+
 '<div class="btns"><span class="tg">Appareils</span>'+bt('data-on="0"',"")+bt('data-on="1"',"")+bt('data-on="2"',"")+'</div>'+
 '<div class="btns"><span class="tg">Préréglages</span>'+bt('data-pr="zxz"',"z → x → z")+bt('data-pr="zz"',"z → (retiré) → z")+bt('data-pr="zx"',"z → x")+bt('data-pr="m"',"0° → 45° → 90°")+'</div>'+
 '<div class="btns">'+bt('data-n="1"',"1 atome")+bt('data-n="100"',"×100")+bt('data-n="1000"',"×1 000")+bt('data-c="1"',"Effacer")+'</div><div class="ro"></div>';
 var svg=el.querySelector("svg");
 function theory(){var ang=th*DEG,f=1,out=[],last=-1,k;for(k=0;k<3;k++)if(st[k].on)last=k;
  for(k=0;k<3;k++){if(!st[k].on){out.push(null);continue}var a=st[k].a*DEG,p=Math.pow(Math.cos((ang-a)/2),2);out.push({inn:f,p:p,pf:f*p,mf:f*(1-p),fin:k===last});f*=p;ang=a}
  return{L:out,last:last}}
 function atom(){var ang=th*DEG,act=[],k,j;for(k=0;k<3;k++)if(st[k].on)act.push(k);tot++;
  for(j=0;j<act.length;j++){k=act[j];var a=st[k].a*DEG,p=Math.pow(Math.cos((ang-a)/2),2),plus=Math.random()<p;S.inn[k]++;
   if(j===act.length-1){if(plus)S.pass[k]++;else S.blk[k]++;return}
   if(plus){S.pass[k]++;ang=a}else{S.blk[k]++;return}}}
 function draw(){var T=theory(),L=T.L,h='<g fill="none" stroke-linecap="round" style="stroke:var(--acc2)">',xs=[78,166,254],sw=function(x){return(1+7*x).toFixed(1)},k,px=17,f=1,fin=false,tx="";
  if(T.last<0){h+='<path d="M17 60H330" style="stroke-width:'+sw(1)+'"/>';tx+='<text x="170" y="100" text-anchor="middle">Aucun appareil : tous les atomes vont tout droit</text>'}
  for(k=0;k<3&&T.last>=0;k++){var x=xs[k],t=L[k];
   if(fin||!t){h+=(fin?'':'<path d="M'+px+' 60H'+(x+34)+'" style="stroke-width:'+sw(f)+'"/>')+'</g><rect x="'+x+'" y="40" width="34" height="40" rx="4" style="fill:none;stroke:var(--mut);stroke-dasharray:4 3"/><g fill="none" stroke-linecap="round" style="stroke:var(--acc2)">';
    tx+='<text x="'+(x+17)+'" y="32" text-anchor="middle" style="fill:var(--mut)">retiré</text>';if(!fin)px=x+34;continue}
   h+='<path d="M'+px+' 60H'+x+'" style="stroke-width:'+sw(f)+'"/>';
   if(t.fin){h+='<path d="M'+(x+34)+' 60L'+(x+62)+' 36" style="stroke-width:'+sw(t.pf)+'"/><path d="M'+(x+34)+' 60L'+(x+62)+' 84" style="stroke-width:'+sw(t.mf)+'"/>';
    tx+='<text x="'+(x+64)+'" y="34">+ '+S.pass[k]+'</text><text x="'+(x+64)+'" y="96">− '+S.blk[k]+'</text>';fin=true}
   else{h+='<path d="M'+(x+17)+' 80V104" style="stroke-width:'+sw(t.mf)+'"/>';tx+='<text x="'+(x+17)+'" y="120" text-anchor="middle">✕ − '+S.blk[k]+'</text>';px=x+34}
   f=t.pf;
   h+='</g><rect x="'+x+'" y="40" width="34" height="40" rx="4" style="fill:var(--surf);stroke:var(--ink);stroke-width:1.6"/><g fill="none" stroke-linecap="round" style="stroke:var(--acc2)">';
   tx+='<text x="'+(x+17)+'" y="64" text-anchor="middle" style="fill:var(--ink);font:700 11px sans-serif">SG'+(k+1)+'</text><text x="'+(x+17)+'" y="32" text-anchor="middle" style="fill:var(--acc);font-weight:700">'+axn(st[k].a)+'</text>'}
  h+='</g><circle cx="12" cy="60" r="5" style="fill:var(--ink)"/><g style="font:10px sans-serif;fill:currentColor">'+tx+'</g>';
  svg.innerHTML=h}
 function ro(){var T=theory(),h="",k;
  for(k=0;k<3;k++){var t=T.L[k];if(!t)continue;
   h+=rb("SG"+(k+1)+" · axe "+axn(st[k].a)+" · P(+) théorique",t.p)+(S.inn[k]?rd('<span class="tg">mesuré</span>',S.pass[k]+" / "+S.inn[k]+" = "+fx(100*S.pass[k]/S.inn[k],1)+" %"):"")}
  if(T.last>=0){var t2=T.L[T.last];h+=rb("Sortie + du dernier appareil (flux total) · théorie",t2.pf)+(tot?rd('<span class="tg">mesuré</span>',S.pass[T.last]+" / "+tot+" = "+fx(100*S.pass[T.last]/tot,1)+" %"):"")}
  h+=rd("Atomes lancés",tot);
  if(T.last>=0&&st[0].on&&!st[1].on&&st[2].on)h+='<div class="m">Appareil central retiré : le dernier SG revoit exactement l’état sélectionné par le premier.</div>';
  el.querySelector(".ro").innerHTML=h}
 function sync(){[0,1,2].forEach(function(k){T$(el,"a"+k,axn(st[k].a));Q$(el,"a"+k).value=st[k].a;
   var b=el.querySelector('[data-on="'+k+'"]');b.textContent="SG"+(k+1)+(st[k].on?" ✓":" ✗ retiré");b.classList.toggle("on",st[k].on)});
  Q$(el,"th").value=th;T$(el,"th",th+"°")}
 function upd(){sync();draw();ro()}
 el.addEventListener("input",function(e){var k=e.target.dataset.s;if(!k)return;if(k==="th")th=v("th");else st[+k[1]].a=v(k);reset();upd()});
 el.addEventListener("click",function(e){var t=e.target.closest(".b");if(!t||!el.contains(t))return;var d=t.dataset;
  if(d.th!=null){th=+d.th;reset()}
  else if(d.on!=null){st[+d.on].on=!st[+d.on].on;reset()}
  else if(d.pr){th=0;reset();
   if(d.pr==="zxz")st=[{on:true,a:0},{on:true,a:90},{on:true,a:0}];
   else if(d.pr==="zz")st=[{on:true,a:0},{on:false,a:90},{on:true,a:0}];
   else if(d.pr==="zx")st=[{on:true,a:0},{on:true,a:90},{on:false,a:0}];
   else st=[{on:true,a:0},{on:true,a:45},{on:true,a:90}]}
  else if(d.n){for(var i=0;i<+d.n;i++)atom()}
  else if(d.c)reset();
  upd()});
 upd()};

/* ================= 5. Paires intriquées, Bell & CHSH ================= */
SIM.bell=function(el){
 var k=0,mode="Q",scat=[],run=null,cv,v=function(x){return V$(el,x)};
 var NM=["|B₀₀⟩ Φ⁺","|B₁₀⟩ Φ⁻","|B₀₁⟩ Ψ⁺","|B₁₁⟩ Ψ⁻"];
 el.innerHTML='<div class="sh">Simulateur · intrication, Bell & CHSH<small>mesures dans le plan xz</small></div>'+
 '<div class="btns">'+NM.map(function(n,i){return bt('data-k="'+i+'"',n)}).join("")+'</div>'+
 '<div class="btns"><span class="tg">Source</span>'+bt('data-mode="Q"',"Nature (quantique)")+bt('data-mode="L"',"Variables cachées locales")+'</div>'+
 '<div class="ctl">'+sl("Werner p","w",0,100,100)+sl("Alice a","a",-180,180,0)+sl("Alice a′","a2",-180,180,90)+sl("Bob b","b",-180,180,45)+sl("Bob b′","b2",-180,180,-45)+'</div>'+
 '<div class="btns">'+bt('data-opt="1"',"Angles optimaux")+bt('data-run="1000"',"CHSH · 1 000 paires")+bt('data-run="20000"',"CHSH · 20 000")+bt('data-sw="1"',"Balayer b")+bt('data-clr="1"',"Effacer")+'</div>'+
 '<canvas class="big" width="380" height="210"></canvas><div class="ro"></div>';
 cv=el.querySelector("canvas");
 function st(){return{r:rho(k,v("w")/100),p:v("w")/100,s:BS[k][0],g:BS[k][1]}}
 function mk(a,b){var o=st();
  if(mode==="Q"){var J=joint(o.r,a,b);return function(){var i=pick(J.P);return[i<2?1:-1,i%2===0?1:-1]}}
  return function(){if(Math.random()<o.p){var lam=(Math.random()*2-1)*PI;return[Math.cos(a-lam)>=0?1:-1,o.s*(Math.cos(-o.g*b-lam)>=0?1:-1)]}
   return[Math.random()<.5?1:-1,Math.random()<.5?1:-1]}}
 function ang(){return[v("a")*DEG,v("a2")*DEG,v("b")*DEG,v("b2")*DEG]}
 function opt(){var g=BS[k][1];Q$(el,"a").value=0;Q$(el,"a2").value=90;Q$(el,"b").value=-g*45;Q$(el,"b2").value=g*45}
 function chsh(N){var A=ang(),pr=[[A[0],A[2]],[A[0],A[3]],[A[1],A[2]],[A[1],A[3]]],E=[],nA=[];
  pr.forEach(function(q){var f=mk(q[0],q[1]),s=0,pa=0,j;for(j=0;j<N;j++){var o=f();s+=o[0]*o[1];if(o[0]>0)pa++}E.push(s/N);nA.push(pa/N)});
  run={E:E,nA:nA,N:N,mode:mode,S:E[0]+E[1]+E[2]-E[3],sg:Math.sqrt(E.reduce(function(t,e){return t+(1-e*e)/N},0))}}
 function sweep(){var a=v("a")*DEG;scat=[];for(var b=-180;b<=180;b+=15){var g=mk(a,b*DEG),s=0,j;for(j=0;j<150;j++){var o=g();s+=o[0]*o[1]}scat.push([b,s/150])}}
 function plot(){var W=380,H=210,c=hd(cv,W,H),L=36,Rr=W-10,T=12,B=H-28,o=st(),a=v("a")*DEG,i;
  function X(b){return L+(b+180)/360*(Rr-L)}function Y(e){return T+(1-(e+1)/2)*(B-T)}
  c.font="10px sans-serif";c.lineWidth=1;c.strokeStyle=css("--line");c.fillStyle=css("--mut");c.textAlign="right";
  [-1,-.5,0,.5,1].forEach(function(e){ln(c,L,Y(e),Rr,Y(e));c.fillText(fx(e,1),L-5,Y(e)+3)});
  c.textAlign="center";[-180,-90,0,90,180].forEach(function(b){ln(c,X(b),T,X(b),B);c.fillText(b+"°",X(b),H-14)});c.fillText("angle de Bob b",(L+Rr)/2,H-2);
  c.setLineDash([5,3]);c.strokeStyle="#f59e0b";c.lineWidth=2;c.beginPath();
  for(i=0;i<=120;i++){var b=-180+i*3,e=o.p*o.s*tri(a+o.g*b*DEG);if(i)c.lineTo(X(b),Y(e));else c.moveTo(X(b),Y(e))}c.stroke();c.setLineDash([]);
  c.strokeStyle=css("--acc2");c.beginPath();
  for(i=0;i<=120;i++){var b2=-180+i*3,e2=joint(o.r,a,b2*DEG).E;if(i)c.lineTo(X(b2),Y(e2));else c.moveTo(X(b2),Y(e2))}c.stroke();
  c.fillStyle=css("--ink");scat.forEach(function(s){c.beginPath();c.arc(X(s[0]),Y(s[1]),3,0,7);c.fill()});
  c.strokeStyle=css("--bad");c.lineWidth=1.2;c.setLineDash([3,3]);[v("b"),v("b2")].forEach(function(b){ln(c,X(b),T,X(b),B)});c.setLineDash([]);
  c.textAlign="left";c.fillStyle=css("--acc2");c.fillText("E(a,b) quantique",L+4,T+10);c.fillStyle="#f59e0b";c.fillText("modèle local (Bell 1964)",L+100,T+10)}
 function ro(){var o=st(),A=ang(),pr=[[A[0],A[2]],[A[0],A[3]],[A[1],A[2]],[A[1],A[3]]],Et=pr.map(function(q){return joint(o.r,q[0],q[1]).E}),
  Sq=Et[0]+Et[1]+Et[2]-Et[3],conc=Math.max(0,(3*o.p-1)/2),h="",nm=["E(a,b)","E(a,b′)","E(a′,b)","E(a′,b′)"];
  h=rd("Source",mode==="Q"?"états quantiques (ρ = p|B⟩⟨B| + (1−p) I/4)":"modèle à variables cachées locales")+
   nm.map(function(n,i){return rd(n+(run&&run.E?" · mesuré "+fx(run.E[i],3):""),"théorie quantique "+fx(Et[i],3))}).join("")+
   rd("|S| théorique (quantique)",fx(Math.abs(Sq),3)+" · limite locale 2 · Tsirelson 2,828")+
   rd("Concurrence · intrication",fx(conc,3)+(o.p>1/3+1e-9?" · intriqué (p > 1/3)":" · séparable (p ≤ 1/3)"))+
   rd("Violation de Bell possible",o.p>R2+1e-9?"oui (p > 1/√2 ≈ 0,707)":"non (p ≤ 0,707)");
  if(run){var z=(Math.abs(run.S)-2)/Math.max(run.sg,1e-9);
   h+='<div class="m"><b>'+run.N.toLocaleString("fr-FR")+' paires par réglage ('+(run.mode==="Q"?"quantique":"variables cachées")+')</b><br>S = '+fx(run.S,3)+' ± '+fx(run.sg,3)+' · taux de victoire au jeu CHSH ≈ '+fx(100*(.5+Math.abs(run.S)/8),1)+' %<br>'+
   (Math.abs(run.S)>2?'|S| > 2 de '+fx(z,1)+' σ : <b>inégalité de Bell violée</b>, aucun modèle local ne peut le reproduire.':'|S| ≤ 2 : compatible avec un modèle local.')+
   '<br>Alice voit « + » dans '+fx(100*run.nA[0],1)+' % (Bob en b) et '+fx(100*run.nA[1],1)+' % (Bob en b′) : sa statistique ne dépend pas du réglage de Bob (pas de signalisation).</div>'}
  el.querySelector(".ro").innerHTML=h}
 function upd(){T$(el,"w",fx(v("w")/100,2));["a","a2","b","b2"].forEach(function(x){T$(el,x,v(x)+"°")});
  [].forEach.call(el.querySelectorAll("[data-k]"),function(b,i){b.classList.toggle("on",i===k)});
  [].forEach.call(el.querySelectorAll("[data-mode]"),function(b){b.classList.toggle("on",b.dataset.mode===mode)});
  plot();ro()}
 el.addEventListener("input",function(e){if(e.target.dataset.s){scat=[];run=null;upd()}});
 el.addEventListener("click",function(e){var t=e.target.closest(".b");if(!t||!el.contains(t))return;var d=t.dataset;
  if(d.k!=null){k=+d.k;opt();scat=[];run=null}
  else if(d.mode){mode=d.mode;scat=[];run=null}
  else if(d.opt){opt();scat=[];run=null}
  else if(d.run)chsh(+d.run);
  else if(d.sw)sweep();
  else if(d.clr){scat=[];run=null}
  upd()});
 opt();upd()};

/* ================= intégration : style, accueil, laboratoire ================= */
var CSS=[
".sim h4{margin:16px 0 6px;font:700 11px var(--sans);letter-spacing:.07em;text-transform:uppercase;color:var(--mut)}",
".sim .ctl label{grid-template-columns:86px 1fr 58px}",
".sim canvas.big{max-width:100%;cursor:default}",
".sim .tg{margin-right:2px}",
".sim select{font:600 12px var(--sans);padding:5px 8px;border-radius:8px;border:1px solid var(--line);background:var(--surf);color:var(--ink)}",
".sim .scr{overflow-x:auto;margin:6px 0;-webkit-overflow-scrolling:touch}",
".sim svg.cd{width:auto;max-width:none;display:block}",
".sim .dot{display:inline-block;width:10px;height:10px;border-radius:50%;margin-right:6px;vertical-align:middle}",
".sim .ro>div>span:first-child{flex:1;min-width:0}",
".sim .ro .pb{flex:0 0 70px}",
".sp-h{all:unset;box-sizing:border-box;width:100%;display:flex;justify-content:space-between;align-items:center;gap:10px;cursor:pointer;font:700 14px var(--sans);color:var(--acc)}",
".sp-h i{font-style:normal;color:var(--mut);font-weight:600;font-size:12px;white-space:nowrap}",
".sp-b{margin-top:12px}",
"#sp-lab .sim{margin-top:12px}",
".sp-entry{margin-top:14px}"
].join("\n");
var TITLES={bloch:"sphère de Bloch",circ:"circuit à 2–3 qubits",mz:"Mach-Zehnder",sg:"Stern-Gerlach en cascade",bell:"intrication, Bell & CHSH"};

function setup(){
 if(!D||!D.getElementById("home"))return;
 var s=D.createElement("style");s.id="simpro-css";s.textContent=CSS;D.head.appendChild(s);

 var s0=G.show;if(typeof s0==="function")G.show=function(id){var l=D.getElementById("sp-lab");if(l)l.hidden=true;return s0.apply(this,arguments)};

 G.initSims=function(root){[].forEach.call(root.querySelectorAll(".sim:not([data-ok])"),function(e){
  e.setAttribute("data-ok","1");var key=e.dataset.sim;if(!SIM[key])return;
  e.innerHTML='<button class="sp-h" type="button" aria-expanded="false"><span>🧪 Simulateur interactif · '+TITLES[key]+'</span><i>Ouvrir ▾</i></button><div class="sp-b" hidden></div>';
  var h=e.firstChild,b=e.lastChild,built=false;
  h.onclick=function(){var o=b.hidden;b.hidden=!o;h.setAttribute("aria-expanded",String(o));h.lastChild.textContent=o?"Fermer ▴":"Ouvrir ▾";if(o&&!built){built=true;SIM[key](b)}}})};

 var f0=G.fig;if(typeof f0==="function")G.fig=function(q){var k=f0(q);if(k)return k;var t=q.th;
  if(/Rabi|Ramsey|Zénon|Calcul quantique|Décohérence|^Qubit$/.test(t))return"bloch";
  if(/Produit tensoriel|Développement|Mesure conjointe|Séparabilité|Factorisation|Matrice des amplitudes|Base de Bell|Entropie d’intrication|Téléportation|Registre/.test(t))return"circ";
  return""};

 var cards=D.getElementById("cards"),entry=D.createElement("div");entry.className="sp-entry";
 entry.innerHTML='<button class="card full" id="sp-open" type="button"><b>🧪 Laboratoire de simulation</b><span>Sphère de Bloch avec bruit et équations de Bloch, circuits à 2–3 qubits, Mach-Zehnder, Stern-Gerlach, tests de Bell</span><em>5 simulateurs interactifs · tirages aléatoires réels</em></button>';
 cards.parentNode.insertBefore(entry,cards.nextSibling);

 var lab=D.createElement("section");lab.id="sp-lab";lab.hidden=true;
 lab.innerHTML='<button class="btn alt" id="sp-back" type="button" style="margin:0">← Accueil</button><h2 style="margin:18px 0 6px">Laboratoire de simulation</h2><p class="lead" style="margin:0 0 12px">Choisissez un simulateur. Chaque tir est un vrai tirage aléatoire selon la règle de Born.</p><div class="sim" style="padding:10px;margin:0"><div class="btns" id="sp-tabs" style="margin:0">'+
  Object.keys(TITLES).map(function(k){return'<button type="button" class="b" data-lab="'+k+'">'+TITLES[k]+'</button>'}).join("")+'</div></div><div id="sp-body"></div>';
 D.getElementById("home").parentNode.appendChild(lab);
 var body=lab.querySelector("#sp-body");
 function openTab(k){[].forEach.call(lab.querySelectorAll("[data-lab]"),function(b){b.classList.toggle("on",b.dataset.lab===k)});
  body.innerHTML="";var d=D.createElement("div");d.className="sim";body.appendChild(d);SIM[k](d)}
 D.getElementById("sp-open").addEventListener("click",function(){["home","quiz","res"].forEach(function(i){var x=D.getElementById(i);if(x)x.hidden=true});lab.hidden=false;openTab("bloch");G.scrollTo(0,0)});
 lab.querySelector("#sp-tabs").addEventListener("click",function(e){var b=e.target.closest("[data-lab]");if(b)openTab(b.dataset.lab)});
 lab.querySelector("#sp-back").addEventListener("click",function(){body.innerHTML="";if(G.home)G.home()})}

if(D){if(D.readyState==="loading")D.addEventListener("DOMContentLoaded",setup);else setup()}
})();
