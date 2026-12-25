// Bakes the light of src/rooms/index.html and writes it back into that file.
//
//   node src/rooms/tools/bake-light.mjs [paths per point, default 768] [path to index.html]
//
// The page builds its own geometry; opened with #bake it hands over triangles, lamps and the points where light is
// needed. A path tracer (WebGPU, in headless Chrome) measures that light, and the results go into the
// <script type="text/plain" id="light-…"> blocks at the end of the page. Run it again after changing anything that
// stands still in the rooms: shapes, places, colours, lamps. Moving parts, textures, screens and views need no bake.
import { spawn } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import http from "node:http";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const PATHS = +(process.argv[2] || 768),
  ONLY = +(process.env.ROOM || -1); // ROOM=2: measure only this room (0 study, 1 ship, 2 observatory, 3 model room) and leave the others dark, for a quick look
const PAGE = resolve(process.argv[3] || join(dirname(fileURLToPath(import.meta.url)), "..", "index.html"));
const CHROME = process.env.CHROME || "C:/Program Files/Google/Chrome/Application/chrome.exe";

// ── the part that runs inside the page ──────────────────────────────────────
async function bake(PATHS, ONLY) {
  const say = (s) => console.log(s),
    t0 = performance.now(),
    { tris, albedo, glow, glows, spots, rooms, charts, ATLAS, LK, LR, weight } = window.__bake;
  const nT = tris.length / 9,
    nS = spots.length / 7;
  say(`${nT} triangles, ${nS} points, ${window.__bake.lights.length} lamps, ${charts.length} charts`);
  // Bounding volume hierarchy: binned surface area heuristic
  const lo = new Float32Array(nT * 3),
    hi = new Float32Array(nT * 3),
    mid = new Float32Array(nT * 3),
    order = new Uint32Array(nT);
  for (let i = 0; i < nT; i++) {
    order[i] = i;
    for (let k = 0; k < 3; k++) {
      const a = tris[i * 9 + k],
        b = tris[i * 9 + 3 + k],
        c = tris[i * 9 + 6 + k];
      lo[i * 3 + k] = Math.min(a, b, c);
      hi[i * 3 + k] = Math.max(a, b, c);
      mid[i * 3 + k] = (lo[i * 3 + k] + hi[i * 3 + k]) / 2;
    }
  }
  const node = new ArrayBuffer(nT * 2 * 32),
    nf = new Float32Array(node),
    nu = new Uint32Array(node);
  let nodes = 1;
  const bounds = (a, b) => {
    const r = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9];
    for (let i = a; i < b; i++) {
      const t = order[i] * 3;
      for (let k = 0; k < 3; k++) {
        if (lo[t + k] < r[k]) r[k] = lo[t + k];
        if (hi[t + k] > r[k + 3]) r[k + 3] = hi[t + k];
      }
    }
    return r;
  };
  const area = (r) => {
    const x = r[3] - r[0],
      y = r[4] - r[1],
      z = r[5] - r[2];
    return x < 0 ? 0 : x * y + y * z + z * x;
  };
  const work = [[0, 0, nT]];
  let depth = 0;
  while (work.length) {
    const [n, a, b, d = 0] = work.pop(),
      r = bounds(a, b),
      o = n * 8;
    depth = Math.max(depth, d);
    nf[o] = r[0];
    nf[o + 1] = r[1];
    nf[o + 2] = r[2];
    nf[o + 4] = r[3];
    nf[o + 5] = r[4];
    nf[o + 6] = r[5];
    let best = [1e30, 0, 0];
    const cb = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9];
    for (let i = a; i < b; i++)
      for (let k = 0; k < 3; k++) {
        const m = mid[order[i] * 3 + k];
        if (m < cb[k]) cb[k] = m;
        if (m > cb[k + 3]) cb[k + 3] = m;
      }
    if (b - a > 2)
      for (let k = 0; k < 3; k++) {
        const w = cb[k + 3] - cb[k];
        if (w < 1e-6) continue;
        const B = 16,
          bb = Array.from({ length: B }, () => [1e9, 1e9, 1e9, -1e9, -1e9, -1e9]),
          bc = new Uint32Array(B);
        for (let i = a; i < b; i++) {
          const t = order[i] * 3,
            q = Math.min(B - 1, Math.floor(((mid[t + k] - cb[k]) / w) * B)),
            z = bb[q];
          bc[q]++;
          for (let j = 0; j < 3; j++) {
            if (lo[t + j] < z[j]) z[j] = lo[t + j];
            if (hi[t + j] > z[j + 3]) z[j + 3] = hi[t + j];
          }
        }
        const R = new Float32Array(B);
        let acc = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9],
          c = 0;
        const grow = (z) => {
          for (let j = 0; j < 3; j++) {
            acc[j] = Math.min(acc[j], z[j]);
            acc[j + 3] = Math.max(acc[j + 3], z[j + 3]);
          }
        };
        for (let q = B - 1; q > 0; q--) {
          grow(bb[q]);
          c += bc[q];
          R[q] = area(acc) * c;
        }
        acc = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9];
        c = 0;
        for (let q = 0; q < B - 1; q++) {
          grow(bb[q]);
          c += bc[q];
          const cost = area(acc) * c + R[q + 1];
          if (c && c < b - a && cost < best[0]) best = [cost, k, cb[k] + (w * (q + 1)) / B, q];
        }
      }
    if (best[0] < area(r) * (b - a) - area(r) * 0.6 || b - a > 8) {
      let i = a,
        j = b - 1;
      const [, k, , q] = best,
        w = cb[k + 3] - cb[k];
      if (best[0] < 1e29) {
        while (i <= j) {
          const m = Math.min(15, Math.floor(((mid[order[i] * 3 + k] - cb[k]) / w) * 16));
          if (m <= q) i++;
          else {
            const t = order[i];
            order[i] = order[j];
            order[j--] = t;
          }
        }
      }
      if (i === a || i === b) i = (a + b) >> 1;
      nu[o + 3] = nodes;
      nu[o + 7] = 0;
      work.push([nodes, a, i, d + 1], [nodes + 1, i, b, d + 1]);
      nodes += 2;
      continue;
    }
    nu[o + 3] = a;
    nu[o + 7] = b - a;
  }
  const tb = new ArrayBuffer(nT * 48),
    tf = new Float32Array(tb),
    tu = new Uint32Array(tb),
    t8 = new Uint8Array(tb);
  for (let i = 0; i < nT; i++) {
    const t = order[i],
      o = i * 12;
    for (let k = 0; k < 3; k++) {
      tf[o + k] = tris[t * 9 + k];
      tf[o + 4 + k] = tris[t * 9 + 3 + k] - tris[t * 9 + k];
      tf[o + 8 + k] = tris[t * 9 + 6 + k] - tris[t * 9 + k];
      t8[o * 4 + 12 + k] = Math.round(Math.min(0.86, albedo[t * 3 + k]) * 255);
    }
    tu[o + 7] = glow[t];
  }
  say(`tree of ${nodes} nodes, depth ${depth}, ${((performance.now() - t0) / 1000).toFixed(1)} s`);

  const adapter = await navigator.gpu.requestAdapter(),
    L = adapter.limits;
  const dev = await adapter.requestDevice({
    requiredLimits: { maxStorageBufferBindingSize: L.maxStorageBufferBindingSize, maxBufferSize: L.maxBufferSize },
  });
  dev.onuncapturederror = (e) => say("GPU: " + e.error.message);
  const buf = (data, usage) => {
    const b = dev.createBuffer({
      size: Math.max(16, Math.ceil(data.byteLength / 16) * 16),
      usage: usage | GPUBufferUsage.COPY_DST,
    });
    dev.queue.writeBuffer(b, 0, data);
    return b;
  };
  const S = GPUBufferUsage.STORAGE,
    sb = new Float32Array(nS * 8);
  for (let i = 0; i < nS; i++) {
    for (let k = 0; k < 3; k++) {
      sb[i * 8 + k] = spots[i * 7 + k];
      sb[i * 8 + 4 + k] = spots[i * 7 + 3 + k];
    }
    sb[i * 8 + 3] = spots[i * 7 + 6];
  }
  // lamps, sorted by room: x = type (0 ball, 1 flat, 2 far away), rooms hold [first, count]
  const lights = window.__bake.lights.flatMap((l) => {
    if (l.type !== 1) return [l];
    const a = Math.hypot(...l.u),
      b = Math.hypot(...l.v),
      n = Math.min(6, Math.max(1, Math.round(a / Math.max(b, 0.12))));
    return [...Array(n)].map((_, i) => ({
      ...l,
      pos: l.pos.map((x, k) => x + (l.u[k] * i) / n),
      u: l.u.map((x) => x / n),
    }));
  }); // long lamps in pieces
  const lb = new Float32Array(Math.max(1, lights.length) * 16),
    range = [];
  let q = 0;
  for (let r = 0; r < rooms; r++) {
    const first = q;
    for (const l of lights)
      if (l.room === r) {
        lb.set(
          [...l.pos, l.type, ...(l.u || [0, 0, 0]), l.r || 0, ...(l.v || [0, 0, 0]), l.group, ...l.color, 0],
          q++ * 16,
        );
      }
    range.push(first, q - first);
  }
  const gb = new Float32Array(Math.max(1, glows.length) * 4);
  glows.forEach((g, i) => gb.set([...g.color, g.group], i * 4));
  const ACC = nS * 64,
    acc = dev.createBuffer({ size: ACC, usage: S | GPUBufferUsage.COPY_SRC }),
    uni = dev.createBuffer({ size: 64, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const code = `
struct U { first:u32, count:u32, pass0:u32, per:u32, lamps:array<vec4u,2>, w:vec4f };   // lamps: first and count for each of up to four rooms
@group(0) @binding(0) var<uniform> u:U;
@group(0) @binding(1) var<storage,read> spots:array<vec4f>;
@group(0) @binding(2) var<storage,read> tri:array<vec4f>;
@group(0) @binding(3) var<storage,read> node:array<vec4f>;
@group(0) @binding(4) var<storage,read> lamp:array<vec4f>;
@group(0) @binding(5) var<storage,read> glow:array<vec4f>;
@group(0) @binding(6) var<storage,read_write> acc:array<vec4f>;
var<private> seed:u32;
fn rnd()->f32{ seed=seed*747796405u+2891336453u; let w=((seed>>((seed>>28u)+4u))^seed)*277803737u; return f32((w>>22u)^w)/4294967296.; }
struct Hit { t:f32, i:u32, back:bool };
fn trace(o:vec3f,d:vec3f,far:f32,any:bool)->Hit{
  var h=Hit(far,0xffffffffu,false); let inv=1./select(d,vec3f(1e-9),abs(d)<vec3f(1e-9)); var stack:array<u32,48>; var sp=0; var n=0u;
  loop { let a=node[n*2u]; let b=node[n*2u+1u]; let cnt=bitcast<u32>(b.w); let lf=bitcast<u32>(a.w);
    if(cnt>0u){ for(var i=lf;i<lf+cnt;i++){ let v0=tri[i*3u].xyz; let e1=tri[i*3u+1u].xyz; let e2=tri[i*3u+2u].xyz; let p=cross(d,e2); let det=dot(e1,p); if(abs(det)<1e-12){continue;} let f=1./det; let s=o-v0; let uu=f*dot(s,p); if(uu< -1e-5||uu>1.00001){continue;} let q=cross(s,e1); let vv=f*dot(d,q); if(vv< -1e-5||uu+vv>1.00001){continue;} let t=f*dot(e2,q);
        if(t>1e-5&&t<h.t){ h.t=t; h.i=i; h.back=det<0.; if(any){return h;} } }
      if(sp==0){break;} sp--; n=stack[sp]; continue; }
    let l0=node[lf*2u].xyz; let l1=node[lf*2u+1u].xyz; let r0=node[lf*2u+2u].xyz; let r1=node[lf*2u+3u].xyz;
    let a0=(l0-o)*inv; let a1=(l1-o)*inv; let an=min(a0,a1); let ax=max(a0,a1); let ln=max(max(an.x,an.y),max(an.z,0.)); let lx=min(min(ax.x,ax.y),min(ax.z,h.t));
    let c0=(r0-o)*inv; let c1=(r1-o)*inv; let cn=min(c0,c1); let cx=max(c0,c1); let rn=max(max(cn.x,cn.y),max(cn.z,0.)); let rx=min(min(cx.x,cx.y),min(cx.z,h.t));
    let hl=ln<=lx; let hr=rn<=rx;
    if(hl&&hr){ let nearL=ln<rn; stack[sp]=select(lf,lf+1u,nearL); sp++; n=select(lf+1u,lf,nearL); } else if(hl){ n=lf; } else if(hr){ n=lf+1u; } else { if(sp==0){break;} sp--; n=stack[sp]; } }
  return h; }
fn basis(n:vec3f)->mat3x3f{ let s=select(-1.,1.,n.z>=0.); let a=-1./(s+n.z); let b=n.x*n.y*a; return mat3x3f(vec3f(1.+s*n.x*n.x*a,s*b,-s*n.x),vec3f(b,s+n.y*n.y*a,-n.y),n); }
fn cosdir(n:vec3f,x:f32,y:f32)->vec3f{ let r=sqrt(x); let p=y*6.2831853; return basis(n)*vec3f(r*cos(p),r*sin(p),sqrt(max(0.,1.-x))); }
// night sky over the hills, seen from the study; nothing in space
// light from outside comes in through a window or not at all (axis, wall, low corner, high corner)
fn open(o:vec3f,d:vec3f)->bool{ ${window.__bake.windows
    .map(([k, at, a0, b0, a1, b1]) => {
      const [c, e] = k ? ["z", "x"] : ["x", "z"],
        f = (x) => x.toFixed(4);
      return `{ var p=o; if(o.${c}>${f(at)}){ p=o+d*((${f(at)}-o.${c})/min(d.${c},-1e-6)); } if(p.${e}>${f(a0 - 0.003)}&&p.${e}<${f(a1 + 0.003)}&&p.y>${f(b0 - 0.003)}&&p.y<${f(b1 + 0.003)}&&(d.${c}<0.||o.${c}<=${f(at)})){ return true; } }`;
    })
    .join(" ")} return false; }
fn sky(d:vec3f,room:u32)->vec3f{ if(room!=0u||d.y<-.02){return vec3f(0.);} return mix(vec3f(.30,.42,.62),vec3f(.10,.17,.34),clamp(d.y*1.6,0.,1.)); }
@compute @workgroup_size(64) fn main(@builtin(global_invocation_id) id:vec3u){
  if(id.x>=u.count){return;} let s=u.first+id.x; let P=spots[s*2u]; let N=spots[s*2u+1u].xyz; let room=u32(P.w); if(u.w.w>=0.&&f32(room)!=u.w.w){return;} let pair=u.lamps[room/2u]; let first=pair[(room%2u)*2u]; let cnt=pair[(room%2u)*2u+1u];
  var L=array<vec3f,3>(vec3f(0.),vec3f(0.),vec3f(0.)); var D=vec3f(0.); var W=0.; var bad=0.; seed=s*1973u+9277u; let j0=rnd(); let j1=rnd(); let j2=rnd(); let j3=rnd(); let j4=rnd();
  for(var k=0u;k<u.per;k++){ let it=u.pass0+k; seed=(s*1973u)^(it*926371u+7u); rnd(); let fi=f32(it);
    var o=P.xyz+N*.0012; var n=N; var thr=vec3f(1.); var dir0=vec3f(0.);
    for(var b=0;b<6;b++){
      if(cnt>0u){ // one lamp, chosen in proportion to what it could give here
        var total=0.; var li=first; var pw=0.; let pick=select(rnd(),fract(j2+fi*.61803399),b==0); var wt:array<f32,128>;
        for(var q=0u;q<cnt;q++){ let a=lamp[(first+q)*4u]; let c=lamp[(first+q)*4u+3u].xyz; var w=dot(c,vec3f(.3,.55,.15)); if(a.w<1.5){ var m=a.xyz; if(a.w>.5){ m+=.5*(lamp[(first+q)*4u+1u].xyz+lamp[(first+q)*4u+2u].xyz); w*=length(cross(lamp[(first+q)*4u+1u].xyz,lamp[(first+q)*4u+2u].xyz)); } let d=m-o; let dd=dot(d,d); w*=(max(0.,dot(n,d)/sqrt(dd))+.12)/max(dd,.01); if(a.w>.5){ w*=max(0.,-dot(normalize(cross(lamp[(first+q)*4u+1u].xyz,lamp[(first+q)*4u+2u].xyz)),d)/sqrt(dd))+.04; } } else { w*=6.28*(1.-lamp[(first+q)*4u+1u].w)*step(0.,dot(n,a.xyz)+.7); } wt[q]=w+1e-7; total+=w+1e-7; }
        var acc0=0.; for(var q=0u;q<cnt;q++){ let p=.65*wt[q]/total+.35/f32(cnt); acc0+=p; if(pick<=acc0||q==cnt-1u){ li=first+q; pw=p; break; } }
        let l0=lamp[li*4u]; let l1=lamp[li*4u+1u]; let l2=lamp[li*4u+2u]; let c=lamp[li*4u+3u].xyz/pw; var d=vec3f(0.); var far=0.; var g=0.;
        if(l0.w<.5){ let z=1.-2.*rnd(); let ph=6.2831853*rnd(); let r=sqrt(1.-z*z); let q=l0.xyz+l1.w*vec3f(r*cos(ph),r*sin(ph),z); d=q-o; let dd=dot(d,d); far=sqrt(dd); d/=far; g=max(0.,dot(n,d))/max(dd,.0025)/3.14159265; }
        else if(l0.w<1.5){ let q=l0.xyz+l1.xyz*select(rnd(),fract(j3+fi*.8191725134),b==0)+l2.xyz*select(rnd(),fract(j4+fi*.6710436067),b==0); let nn=cross(l1.xyz,l2.xyz); let A=length(nn); d=q-o; let dd=dot(d,d); far=sqrt(dd); d/=far; g=max(0.,dot(n,d))*max(0.,-dot(nn/A,d))*A/max(dd,.0009)/3.14159265; }
        else { let ca=l1.w; let z=1.-rnd()*(1.-ca); let ph=6.2831853*rnd(); let r=sqrt(max(0.,1.-z*z)); d=basis(l0.xyz)*vec3f(r*cos(ph),r*sin(ph),z); far=1e4; g=max(0.,dot(n,d))*2.*(1.-ca); if(!open(o,d)){ g=0.; } }
        if(g>0.){ let h=trace(o,d,far-.002,true); if(h.i==0xffffffffu){ var c2=thr*c*g; if(b>0){ c2=min(c2,vec3f(2.)); } let gi=u32(l2.w); L[gi]+=c2; let w=dot(c2,vec3f(.3,.55,.15))*u.w[gi]; D+=w*select(dir0,d,b==0); W+=w; } } }
      var x=rnd(); var y=rnd(); if(b==0){ x=fract(j0+fi*.7548776662); y=fract(j1+fi*.5698402910); }
      let d=cosdir(n,x,y); if(b==0){dir0=d;}
      let h=trace(o,d,1e4,false);
      if(h.i==0xffffffffu){ if(!open(o,d)){break;} let c=thr*sky(d,room); L[2]+=c; let w=dot(c,vec3f(.3,.55,.15))*u.w[2]; D+=w*dir0; W+=w; break; }
      if(h.back){ if(b==0){bad+=1.;} break; }
      let t0=tri[h.i*3u]; let e1=tri[h.i*3u+1u]; let gi=bitcast<u32>(e1.w); if(gi>0u){ let e=glow[gi-1u]; let c=thr*e.xyz; let q=u32(e.w); L[q]+=c; let w=dot(c,vec3f(.3,.55,.15))*u.w[q]; D+=w*dir0; W+=w; }
      let a=unpack4x8unorm(bitcast<u32>(t0.w)).xyz; thr*=a; if(b>1){ let p=clamp(max(thr.x,max(thr.y,thr.z))*1.6,.05,1.); if(rnd()>p){break;} thr/=p; }
      n=normalize(cross(e1.xyz,tri[h.i*3u+2u].xyz)); o=o+d*h.t+n*.0012; } }
  let i=s*4u; acc[i]+=vec4f(L[0],bad); acc[i+1u]+=vec4f(L[1],f32(u.per)); acc[i+2u]+=vec4f(L[2],0.); acc[i+3u]+=vec4f(D,W); }`;
  const mod = dev.createShaderModule({ code });
  for (const m of (await mod.getCompilationInfo()).messages) say(m.lineNum + ": " + m.message);
  const pipe = await dev.createComputePipelineAsync({ layout: "auto", compute: { module: mod, entryPoint: "main" } });
  const bufs = [
    buf(sb, S),
    buf(new Uint8Array(tb), S),
    buf(new Uint8Array(node, 0, nodes * 32), S),
    buf(lb, S),
    buf(gb, S),
  ];
  const group = dev.createBindGroup({
    layout: pipe.getBindGroupLayout(0),
    entries: [uni, ...bufs, acc].map((b, i) => ({ binding: i, resource: { buffer: b } })),
  });
  let chunk = 1 << 15,
    t1 = performance.now(),
    told = 0;
  const per = 4,
    todo = Math.ceil(PATHS / per) * nS;
  let done = 0;
  for (let p = 0; p < PATHS; p += per)
    for (let f = 0; f < nS; ) {
      const c = Math.min(chunk, nS - f),
        ub = new ArrayBuffer(64);
      new Uint32Array(ub).set([f, c, p, per, ...range]);
      new Float32Array(ub).set([...weight, ONLY], 12);
      dev.queue.writeBuffer(uni, 0, ub);
      const e = dev.createCommandEncoder(),
        z = e.beginComputePass();
      z.setPipeline(pipe);
      z.setBindGroup(0, group);
      z.dispatchWorkgroups(Math.ceil(c / 64));
      z.end();
      const t = performance.now();
      dev.queue.submit([e.finish()]);
      await dev.queue.onSubmittedWorkDone();
      const ms = performance.now() - t;
      f += c;
      done += c;
      chunk = Math.max(4096, Math.min(1 << 21, Math.round((chunk * Math.min(2, Math.max(0.4, 110 / ms))) / 64) * 64));
      if (performance.now() - told > 15000) {
        told = performance.now();
        const x = done / todo;
        say(
          `${(x * 100).toFixed(0)} %, ${((performance.now() - t1) / 1000).toFixed(0)} s, about ${((((performance.now() - t1) / 1000) * (1 - x)) / x).toFixed(0)} s to go`,
        );
      }
    }
  // Read back in pieces and normalise
  const out = new Float32Array(nS * 12),
    bad = new Float32Array(nS),
    step = 1 << 20;
  for (let f = 0; f < nS; f += step) {
    const c = Math.min(step, nS - f),
      r = dev.createBuffer({ size: c * 64, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ }),
      e = dev.createCommandEncoder();
    e.copyBufferToBuffer(acc, f * 64, r, 0, c * 64);
    dev.queue.submit([e.finish()]);
    await r.mapAsync(GPUMapMode.READ);
    const a = new Float32Array(r.getMappedRange());
    for (let i = 0; i < c; i++) {
      const o = (f + i) * 12,
        k = i * 16,
        n = a[k + 7],
        w = a[k + 15] || 1;
      bad[f + i] = a[k + 3] / n;
      for (let j = 0; j < 3; j++) {
        out[o + j] = a[k + j] / n;
        out[o + 3 + j] = a[k + 4 + j] / n;
        out[o + 6 + j] = a[k + 8 + j] / n;
        out[o + 9 + j] = a[k + 12 + j] / w;
      }
    }
    r.unmap();
    r.destroy();
  }
  const enc = (x) => Math.max(0, Math.min(255, (Math.log2(1 + x * LK) / LR) * 255)),
    byte = Math.round;
  // Light map: mend points that lie inside other things and smooth the grain. Every chart is stretched to the full range of its
  // picture, for each colour on its own: walls with little contrast then keep their fine shades, and as the three colours look
  // almost the same after that, the compression, which is rough on colour, does little harm.
  const layers = [0, 1, 2, 3].map(() => new Uint8ClampedArray(ATLAS * ATLAS * 4).fill(128)),
    spans = new Uint8Array(charts.length * 24); // per chart and picture: the lowest red, green and blue, then the highest
  for (const l of layers) for (let i = 3; i < l.length; i += 4) l[i] = 255;
  let s = 0,
    nth = 0;
  for (const c of charts) {
    const { w, h } = c,
      n = w * h;
    let A = new Float32Array(n * 12),
      ok = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      ok[i] = bad[s + i] < 0.2;
      for (let k = 0; k < 9; k++) A[i * 12 + k] = Math.log2(1 + out[(s + i) * 12 + k] * LK) / LR;
      for (let k = 9; k < 12; k++) A[i * 12 + k] = out[(s + i) * 12 + k] * 0.5 + 0.5;
    }
    s += n;
    if (!ok.some((x) => x)) ok.fill(1);
    for (let pass = 0; pass < 600; pass++) {
      let left = 0;
      const nk = ok.slice();
      for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++) {
          const i = y * w + x;
          if (ok[i]) continue;
          const m = new Float32Array(12);
          let q = 0;
          for (const [dx, dy] of [
            [1, 0],
            [-1, 0],
            [0, 1],
            [0, -1],
            [1, 1],
            [-1, 1],
            [1, -1],
            [-1, -1],
          ]) {
            const X = x + dx,
              Y = y + dy;
            if (X < 0 || Y < 0 || X >= w || Y >= h || !ok[Y * w + X]) continue;
            q++;
            for (let k = 0; k < 12; k++) m[k] += A[(Y * w + X) * 12 + k];
          }
          if (q) {
            for (let k = 0; k < 12; k++) A[i * 12 + k] = m[k] / q;
            nk[i] = 1;
          } else left++;
        }
      ok = nk;
      if (!left) break;
    }
    if (Math.min(w, h) > 3)
      for (let pass = 0; pass < 2; pass++) {
        const B = A.slice(),
          m = [];
        for (let y = 0; y < h; y++)
          for (let x = 0; x < w; x++)
            for (let g = 0; g < 3; g++) {
              const o = (y * w + x) * 12 + g * 3;
              m.length = 0;
              for (let dy = -1; dy <= 1; dy++)
                for (let dx = -1; dx <= 1; dx++) {
                  if (!dx && !dy) continue;
                  const X = x + dx,
                    Y = y + dy;
                  if (X < 0 || Y < 0 || X >= w || Y >= h) continue;
                  const j = (Y * w + X) * 12 + g * 3;
                  m.push(A[j] + A[j + 1] + A[j + 2]);
                }
              m.sort((a, b) => b - a);
              const v = A[o] + A[o + 1] + A[o + 2],
                top = m[1] || v;
              if (v > top) for (let k = 0; k < 3; k++) B[o + k] = (A[o + k] * top) / v;
              const low = m[m.length - 2];
              if (v < low) for (let k = 0; k < 3; k++) B[o + k] = A[o + k] + (low - v) / 3;
            }
        A = B;
      } // no point may outshine its neighbours: such sparks are luck, not light
    const sig = 0.02 + 0.5 / Math.sqrt(PATHS);
    for (const st of [1, 2]) {
      if (Math.min(w, h) < 4) break;
      const B = new Float32Array(n * 12);
      for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++)
          for (let g = 0; g < 4; g++) {
            const i = (y * w + x) * 12 + g * 3;
            let a0 = 0,
              a1 = 0,
              a2 = 0,
              W = 0;
            for (let dy = -2; dy <= 2; dy++)
              for (let dx = -2; dx <= 2; dx++) {
                const X = x + dx * st,
                  Y = y + dy * st;
                if (X < 0 || Y < 0 || X >= w || Y >= h) continue;
                const j = (Y * w + X) * 12 + g * 3,
                  e = (A[j] - A[i] + A[j + 1] - A[i + 1] + A[j + 2] - A[i + 2]) / 3 / sig,
                  z = Math.exp(-(dx * dx + dy * dy) * 0.3 - e * e);
                a0 += z * A[j];
                a1 += z * A[j + 1];
                a2 += z * A[j + 2];
                W += z;
              }
            B[i] = a0 / W;
            B[i + 1] = a1 / W;
            B[i + 2] = a2 / W;
          }
      A = B;
    }
    const R = spans.subarray(nth * 24, ++nth * 24);
    for (let k = 0; k < 12; k++) {
      let lo = 1,
        hi = 0;
      for (let i = k; i < n * 12; i += 12) {
        lo = Math.min(lo, A[i]);
        hi = Math.max(hi, A[i]);
      }
      const at = k + 3 * Math.floor(k / 3),
        l = Math.max(0, Math.min(254, Math.floor(lo * 255)));
      R[at] = l;
      R[at + 3] = Math.max(l + 1, Math.min(255, Math.ceil(hi * 255)));
      for (let i = k; i < n * 12; i += 12) A[i] = (A[i] * 255 - l) / (R[at + 3] - l);
    }
    for (let y = -2; y < h + 2; y++)
      for (let x = -2; x < w + 2; x++) {
        const X = c.x + x,
          Y = c.y + y;
        if (X < 0 || Y < 0 || X >= ATLAS || Y >= ATLAS) continue;
        const i = (Math.min(h - 1, Math.max(0, y)) * w + Math.min(w - 1, Math.max(0, x))) * 12,
          o = (Y * ATLAS + X) * 4;
        for (let g = 0; g < 4; g++)
          for (let k = 0; k < 3; k++) layers[g][o + k] = byte(Math.min(1, Math.max(0, A[i + g * 3 + k])) * 255);
      }
  }
  const b64 = async (b) => {
      const u = new Uint8Array(await b.arrayBuffer());
      let r = "";
      for (let i = 0; i < u.length; i += 32768) r += String.fromCharCode(...u.subarray(i, i + 32768));
      return btoa(r);
    },
    res = {};
  for (let g = 0; g < 4; g++) {
    const c = new OffscreenCanvas(ATLAS, ATLAS),
      x = c.getContext("2d");
    x.putImageData(new ImageData(layers[g], ATLAS, ATLAS), 0, 0);
    res["light-" + g] = await b64(await c.convertToBlob({ type: "image/webp", quality: 0.93 }));
  }
  // Vertices: smooth the grain between neighbours that face the same way and are about equally lit
  const nV = nS - s,
    sv = 0.025 + 0.6 / Math.sqrt(PATHS),
    code9 = new Float32Array(nV * 12);
  for (let i = 0; i < nV; i++)
    for (let k = 0; k < 12; k++) {
      const x = out[(s + i) * 12 + k];
      code9[i * 12 + k] = k < 9 ? Math.log2(1 + x * LK) / LR : x;
    }
  const fine = new Float32Array(code9),
    left = new Uint8Array(nV).fill(1),
    near = new Int32Array(4096);
  for (const size of [0.005, 0.011, 0.024]) {
    const M = 1 << 21,
      H = (x, y, z) => ((x * 73856093) ^ (y * 19349663) ^ (z * 83492791)) & (M - 1),
      cell = (i, k) => Math.floor(spots[(s + i) * 7 + k] / size),
      head = new Int32Array(M).fill(-1),
      next = new Int32Array(nV);
    for (let i = 0; i < nV; i++)
      if (bad[s + i] < 0.2) {
        const h = H(cell(i, 0), cell(i, 1), cell(i, 2));
        next[i] = head[h];
        head[h] = i;
      }
    for (let i = 0; i < nV; i++) {
      if (!left[i]) continue;
      const p = (s + i) * 7,
        X = cell(i, 0),
        Y = cell(i, 1),
        Z = cell(i, 2);
      let m = 0;
      for (let a = -1; a < 2; a++)
        for (let b = -1; b < 2; b++)
          for (let c = -1; c < 2; c++)
            for (let j = head[H(X + a, Y + b, Z + c)]; j >= 0 && m < 4096; j = next[j]) {
              const q = (s + j) * 7,
                d =
                  (spots[q] - spots[p]) ** 2 + (spots[q + 1] - spots[p + 1]) ** 2 + (spots[q + 2] - spots[p + 2]) ** 2;
              if (
                d < size * size &&
                spots[q + 6] === spots[p + 6] &&
                spots[q + 3] * spots[p + 3] + spots[q + 4] * spots[p + 4] + spots[q + 5] * spots[p + 5] > 0.8
              )
                near[m++] = j;
            }
      if (m < 16 && size < 0.02) continue;
      left[i] = 0;
      if (!m) continue;
      const hop = Math.max(1, m >> 6),
        lost = bad[s + i] >= 0.2;
      for (let g = 0; g < 4; g++) {
        const o = i * 12 + g * 3;
        let W = 0,
          a0 = 0,
          a1 = 0,
          a2 = 0;
        for (let u = 0; u < m; u += hop) {
          const j = near[u],
            q = j * 12 + g * 3,
            r = (s + j) * 7,
            d =
              ((spots[r] - spots[p]) ** 2 + (spots[r + 1] - spots[p + 1]) ** 2 + (spots[r + 2] - spots[p + 2]) ** 2) /
              (size * size),
            f =
              (code9[q] + code9[q + 1] + code9[q + 2] - code9[o] - code9[o + 1] - code9[o + 2]) /
              3 /
              (g < 3 ? sv : 0.35),
            z = Math.exp(-1.5 * d - (lost ? 0 : f * f));
          a0 += z * code9[q];
          a1 += z * code9[q + 1];
          a2 += z * code9[q + 2];
          W += z;
        }
        if (W > 0) {
          fine[o] = a0 / W;
          fine[o + 1] = a1 / W;
          fine[o + 2] = a2 / W;
        }
      }
    }
  }
  for (let i = 0; i < nV; i++)
    for (let k = 0; k < 12; k++)
      out[(s + i) * 12 + k] = k < 9 ? (2 ** (fine[i * 12 + k] * LR) - 1) / LK : fine[i * 12 + k];
  // … 12 bytes each, stored as differences per column so that they compress well
  const V = new Uint8Array(nV * 12);
  for (let i = 0; i < nV; i++) {
    const o = (s + i) * 12,
      r = [0, 1, 2].flatMap((g) => [
        enc(out[o + g * 3]),
        enc(out[o + g * 3 + 1]),
        enc(out[o + g * 3 + 2]),
        out[o + 9 + g] * 127.5 + 127.5,
      ]);
    for (let k = 0; k < 12; k++) V[i + k * nV] = byte(r[k]);
  }
  for (let k = 0; k < 12; k++) for (let i = nV - 1; i > 0; i--) V[k * nV + i] -= V[k * nV + i - 1];
  const zip = (b) => new Response(new Blob([b]).stream().pipeThrough(new CompressionStream("gzip"))).blob();
  res["light-v"] = await b64(await zip(V));
  res["light-r"] = await b64(await zip(spans));
  res["light-key"] = window.__bake.key;
  say(
    `done in ${((performance.now() - t0) / 1000).toFixed(0)} s, ` +
      Object.entries(res)
        .map(([k, v]) => k + " " + (v.length / 1024).toFixed(0) + " KB")
        .join(", "),
  );
  window.__light = res;
  return Object.keys(res);
}

// ── the part that runs here ─────────────────────────────────────────────────
const html = readFileSync(PAGE, "utf8"),
  dir = mkdtempSync(join(tmpdir(), "bake-"));
const server = http
  .createServer((q, r) => {
    r.setHeader("content-type", "text/html; charset=utf-8");
    r.end(q.url === "/" ? html : "");
  })
  .listen(0, "127.0.0.1"); // 0: any port that is free
const chrome = spawn(
  CHROME,
  [
    "--headless=new",
    "--remote-debugging-port=0",
    `--user-data-dir=${dir}`,
    "--use-angle=d3d11",
    "--enable-gpu",
    "--ignore-gpu-blocklist",
    "--no-first-run",
    "about:blank",
  ],
  { stdio: "ignore" },
);
const nap = (ms) => new Promise((r) => setTimeout(r, ms));
let url;
for (let i = 0; i < 80 && !url; i++) {
  await nap(150);
  try {
    url = (
      await (
        await fetch(`http://127.0.0.1:${readFileSync(join(dir, "DevToolsActivePort"), "utf8").split("\n")[0]}/json`)
      ).json()
    ).find((t) => t.type === "page")?.webSocketDebuggerUrl;
  } catch {}
}
const ws = new WebSocket(url);
await new Promise((r) => (ws.onopen = r));
ws.onclose = () => {
  for (const [, no] of wait.values()) no(new Error("Chrome closed"));
};
let id = 0,
  broken = "";
const wait = new Map(),
  send = (method, params = {}) =>
    new Promise((a, b) => {
      wait.set(++id, [a, b]);
      ws.send(JSON.stringify({ id, method, params }));
    });
ws.onmessage = (e) => {
  const m = JSON.parse(e.data);
  if (m.id) {
    const [a, b] = wait.get(m.id);
    wait.delete(m.id);
    m.error ? b(new Error(m.error.message)) : a(m.result);
  } else if (m.method === "Runtime.consoleAPICalled")
    console.log(" ", ...m.params.args.map((a) => a.value ?? a.description));
  else if (m.method === "Runtime.exceptionThrown") {
    broken = m.params.exceptionDetails.exception?.description;
    console.log("  !", broken);
  }
};
const run = async (expression) => {
  const r = await send("Runtime.evaluate", { expression, awaitPromise: true, returnByValue: true });
  if (r.exceptionDetails) throw new Error(r.exceptionDetails.exception?.description || r.exceptionDetails.text);
  return r.result.value;
};
try {
  await send("Runtime.enable");
  await send("Page.enable");
  await send("Page.navigate", { url: `http://localhost:${server.address().port}/#bake` });
  for (let i = 0; !(await run("!!window.__bake").catch(() => 0)); i++) {
    if (i > 300 || broken) throw new Error("The page did not hand over its geometry");
    await nap(200);
  }
  const names = await run(`(${bake})(${PATHS}, ${ONLY})`);
  let page = html;
  for (const n of names) {
    const data = await run(`window.__light['${n}']`),
      re = new RegExp(`(<script type="text/plain" id="${n}">)[^<]*(</script>)`);
    if (!re.test(page)) throw new Error("No block for " + n);
    page = page.replace(re, (_, a, b) => a + data + b);
  }
  writeFileSync(PAGE, page);
  console.log(`Wrote ${PAGE}, ${(page.length / 1048576).toFixed(1)} MB`);
} catch (e) {
  console.log("Failed: " + e.message);
  process.exitCode = 1;
} finally {
  await send("Browser.close").catch(() => {});
  chrome.kill();
  server.close();
  await nap(500);
  rmSync(dir, { recursive: true, force: true, maxRetries: 20, retryDelay: 200 });
  process.exit();
}
