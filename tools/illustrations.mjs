// From the repository root:
// npm install --no-save --prefix target/art @napi-rs/canvas@0.1.80
// node tools/illustrations.mjs  (requires ffmpeg)
// Render original prints. Each frame uses the same paper fibers and ink density.
import { createCanvas, GlobalFonts, loadImage } from "../target/art/node_modules/@napi-rs/canvas/index.js";
import { readFileSync, writeFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
process.chdir(fileURLToPath(new URL("../",import.meta.url)));
for (const face of ["Sora","Lilex"]) GlobalFonts.registerFromPath("tools/art/"+face+"-variable.ttf",face);
const stats=JSON.parse(readFileSync("benchmarks/results.json","utf8")).results;
const ink="#182840", blue="#3c50a4", violet="#798ed8", wash="#d5def4", paper="#f3f1e8", trace="#aeb7ce";
const logo=await loadImage(Buffer.from(readFileSync("tools/art/supersonic.svg","utf8").replaceAll('fill="white"','fill="'+ink+'"')));
const {sin,cos,PI}=Math, tau=PI*2;
let c;
function type(str,x,y,px,color=ink,align="left",font="Lilex",weight=500){
  c.fillStyle=color; c.textAlign=align; c.font=weight+" "+px+"px "+font;
  c.fillText(str,x,y);
}
function stroke(color,width=1.25){ c.strokeStyle=color;c.lineWidth=width;c.stroke(); }
function rule(x,y,u,v,color=trace,w=1.3){
  c.beginPath(); c.moveTo(x,y); c.lineTo(u,v); stroke(color,w);
}
function dot(x,y,r,color,border){
  c.beginPath(); c.arc(x,y,r,0,tau); c.fillStyle=color;c.fill();
  if(border)stroke(border,1.4);
}
function reg(x,y,r=8){
  rule(x-r,y,x+r,y);rule(x,y-r,x,y+r);
}
function grid(cx,cy,r,col,phase=0){
  c.save(); c.translate(cx,cy); c.rotate(0.28);
  c.beginPath();
  for(const d of [-1,1])for(let k=-r*2;k<=r*2;k+=10){
    for(let j=-r*1.6;j<=r*1.6;j+=3){
      const f=k+14*sin(j*.035+k*.022+phase)+5*cos(j*.06-k*.011);
      const x=d===1?j:f, y=d===1?f:j;
      if(j===-r*1.6)c.moveTo(x,y);else c.lineTo(x,y);
    }
  }
  stroke(col,1.18);c.restore();
}
function title(){
  const cx=1013, cy=240, cell=63, side=cell*5, half=side/2;
  // Sora capitals extend 117 px above and 5 px below their baseline.
  // Align the ink center to the horizontal TENET row.
  const baseline = cy + (117 - 5) / 2;
  c.drawImage(logo,68,74,268,28.5);
  c.font="600 153px Sora";
  let left=58;
  for(const ch of "SATOR"){
    type(ch,left,baseline,153,ink,"left","Sora",600);
    left+=c.measureText(ch).width-8;
  }
  rule(634,cy,1400,cy);rule(cx,17,cx,463);
  for(const sign of [-1,1]){
    c.save();c.translate(cx,cy); c.scale(sign,sign);
    const R=149;
    for(const [i,color] of [blue,violet].entries()){
      c.save();
      c.beginPath();c.arc(half,0,R,-PI/2+i*PI/2,i*PI/2);c.lineTo(half,0);c.closePath();
      c.fillStyle=i?wash:color;c.fill();c.clip();
      grid(half,0,R,i?blue:paper,.15);c.restore();
    }
    c.beginPath();c.arc(half,0,R+25,-PI/2,PI/2);stroke(blue,1.15);
    dot(half+25+R,0,6,blue);
    c.restore();
  }
  const words=["SATOR","AREPO","TENET","OPERA","ROTAS"];
  for(let j=0;j<5;j++)for(let i=0;i<5;i++){
    const x=cx+(i-2)*cell,y=cy+(j-2)*cell;
    const cross=i===2||j===2;
    c.fillStyle=cross?blue:ink;
    c.fillRect(x-cell/2,y-cell/2,cell+0.4,cell+0.4);
    type(words[j][i],x,y+12,35,paper,"center","Lilex",500);
  }
  for(const s of [-1,1]){
    dot(cx,cy+s*193,7,paper,blue);
    reg(cx+s*half,cy-186);reg(cx+s*half,cy+186);
  }
  for(let i=0;i<5;i++) {
    const x=72+i*107;
    rule(x,392,x+90,392,i===2?blue:trace,1.5);
    dot(x,392,3.5,i===2?blue:ink);
    type(words[i],x,425,19,i===2?blue:ink);
  }
}
function carry(t){
  const stage=Math.min(4,Math.floor(t/9)),u=(t%9)/9;
  type("15 + 1",48,84,45,ink,"left","Sora",600);
  type("1111 + 0001",1007,78,22,blue,"right");
  rule(50,226,1006,226,blue,1.5);
  for(let i=0;i<4;i++){
    const x=882-193*i,done=i<stage,active=i===stage;
    const color=done?blue:active?violet:trace;
    type(i?"1 + 0":"1 + 1",x,141,21,ink,"center");
    rule(x,150,x,318,trace);
    dot(x,226,62,paper,color);
    c.save();c.clip();grid(x,226,64,color,i);c.restore();
    dot(x,226,40,done?blue:paper,color);
    type(String(i),x,234,23,done?paper:ink,"center");
    type(done?"0":"·",x,362,38,done?blue:trace,"center","Sora",600);
    if(active){
      const q=u*u*(3-2*u);
      const dx=x+97-193*q;
      const y=226-71*sin(q*PI);
      dot(dx,y,11,blue,paper);
    }
  }
  reg(50,226);reg(1006,226);
  dot(110,226,9,stage===4?blue:paper,blue);
  rule(110,237,110,318);
  type(stage===4?"1":"·",110,362,38,stage===4?blue:trace,"center","Sora",600);
  type("Carry",110,196,18,blue,"center");
  type(stage===4?"= 16":"",1005,364,27,ink,"right");
}
function net(t){
  const nodes=[[97,116,"40"],[97,270,"2"],[309,240,"+"],[525,110,"<"],[525,281,"42"],[747,206,"?"],[957,206,"42"]];
  const paths=[[0,2,0],[1,2,0],[0,3,0],[2,3,1],[2,4,1],[3,5,2],[4,5,2],[5,6,3]];
  for(const [a,b,i] of paths){
    const [x,y]=nodes[a],[u,v]=nodes[b],mid=(x+u)/2;
    const q=Math.min(1,Math.max(0,(t-i*10)/10));
    c.beginPath(); c.moveTo(x,y);
    if(a===0&&b===3) c.bezierCurveTo(x+115,22,u-120,18,u,v);
    else c.bezierCurveTo(mid,y,mid,v,u,v);
    stroke(q===1?blue:trace,2);
    if(q>0&&q<1){
      const f=1-q,arc=a===0&&b===3;
      const bez=(a,b,d,e)=>f*f*f*a+3*f*f*q*b+3*f*q*q*d+q*q*q*e;
      dot(bez(x,arc?x+115:mid,arc?u-120:mid,u),bez(y,arc?22:y,arc?18:v,v),8,blue);
    }
  }
  nodes.forEach(([x,y,l],i)=>{
    const hot=t>=[0,0,9,19,19,29,39][i];
    const ring=[2,3,5].includes(i);
    if(ring){
      dot(x,y,61,paper,hot?blue:trace);
      c.save();c.clip();grid(x,y,64,hot?blue:violet);c.restore();
    }
    dot(x,y,39,!hot?paper:ring?ink:blue,hot?ink:trace);
    type(l,x,y+10,30,hot?paper:ink,"center");
  });
  type("42 < 40",525,36,20,ink,"center");
  type(t>=20?"false":"",662,97,21,blue,"center");
  type("select",747,301,19,ink,"center");
}
function chart(t){
  const page=Math.floor(t/36),j=Math.floor(t%36/3);
  const rows=stats.filter(r=>r.case===["dot","nearest","spring"][page]);
  const max=Math.max(...rows.flatMap(r=>Object.values(r.summary).map(x=>x.max_ns)));
  type(["8-bit dot products","Nearest point in 2D","Damped springs"][page],43,65,33,ink,"left","Sora",600);
  type("Median time (ms)",1010,62,19,ink,"right");
  for(const [col,r] of rows.entries()){
    const x=164+col*441;
    type(r.threads===1?"1 worker":"4 workers",x,126,21,ink);
    rule(x,144,x,358,ink,1);
    Object.entries(r.summary).forEach(([name,v],i)=>{
      const y=179+i*54,w=291*v.median_ns/max;
      if(!col)type(name,43,y+7,22,i===0?blue:ink);
      c.fillStyle=i===0?blue:wash;c.fillRect(x,y-11,w,22);
      c.save();c.beginPath();c.rect(x,y-11,w,22);c.clip();
      for(let k=0;k<w+25;k+=6)rule(x+k-22,y+11,x+k,y-11,i===0?violet:blue,1);
      c.restore();
      dot(x+291*r.samples[j].ns[name]/max,y,5.6,ink,paper);
      type((v.median_ns/1e6).toFixed(1),x+400,y+7,21,ink,"right");
    });
  }
}
function print(name,w,h,count,fn){
  const canvas=createCanvas(w,h); c=canvas.getContext("2d");
  const frames=[];
  let seed=13;
  function sample(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296-.5}
  const grain=Int8Array.from({length:w*h},()=>Math.round((sample()+sample()+sample())*9));
  for(let t=0;t<count;t++){
    c.fillStyle=paper;c.fillRect(0,0,w,h);fn(t);
    const pixels=c.getImageData(0,0,w,h),d=pixels.data;
    for(let i=0;i<grain.length;i++){
      for(let channel=0;channel<3;channel++)d[4*i+channel]+=grain[i];
    }
    c.putImageData(pixels,0,0);
    if(count===1){writeFileSync("media/"+name+".png",canvas.toBuffer("image/png"));return;}
    frames.push(Buffer.from(d.buffer));
  }
  execFileSync("ffmpeg",["-loglevel","error","-y","-f","rawvideo","-pixel_format","rgba","-video_size",w+"x"+h,"-framerate","9","-i","pipe:0","-filter_complex","split[a][b];[a]palettegen[p];[b][p]paletteuse=dither=none:diff_mode=rectangle","-loop","0","media/"+name+".gif"],{input:Buffer.concat(frames)});
}
print("sator",1440,480,1,title);
if (!process.argv.includes("--cover")) {
  print("carry",1056,414,54,carry);
  print("net",1056,366,54,net);
  print("benchmark",1056,402,108,chart);
}
