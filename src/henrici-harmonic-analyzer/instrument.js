/* Tatjana van Vark's Henrici analyzer, Ede, 2006.
   Right-handed working coordinates: X across the rails, Y up, Z toward
   the operator. The shaft axis is the local origin in plan view.
   The 2022 sketch supplies the rolling diameters. Frame and carriage
   dimensions are estimates from DSC01351, DSC01370, DSC01292 and DSCN0765. */
function makeInstrument(T, scene, renderer) {
  const { TAU, span, settings } = Analyzer,
    pi = Math.PI;
  const ballR = 25.4,
    trackR = 12.38,
    driverR = 11,
    registerR = 11.1125;
  const ballY = trackR + driverR + ballR,
    offset = 139,
    pitch = 158;
  const V = (...v) => new T.Vector3(...v);
  const metal = (color, roughness, metalness = 1, opt = {}) =>
    new T.MeshStandardMaterial({ color, roughness, metalness, ...opt });
  const black = metal(0x222934, 0.34, 0.81),
    edge = metal(0x444951, 0.3, 0.85),
    satin = metal(0x161a20, 0.4, 0.65);
  const chrome = metal(0xdadce0, 0.19),
    steel = metal(0xbfc4c9, 0.26),
    dark = metal(0x5b5e60, 0.26);
  const brass = metal(0xdab174, 0.27),
    ivory = metal(0xe3e0d6, 0.39, 0.04),
    mirror = metal(0xfcfaf7, 0.07);
  const ink = metal(0x121418, 0.6, 0.1),
    wire = metal(0xa6a7a5, 0.32, 0.84);
  // Circular tool marks on turned faces. The glints follow the light
  // as the viewing angle changes, independently of the wheel rotation.
  const brushed = new T.ShaderMaterial({
    vertexShader: `
      varying vec2 disc;
      varying vec3 eye;
      void main(){
        disc=uv-.5;
        vec4 v=modelViewMatrix*vec4(position,1.);
        eye=v.xyz;
        gl_Position=projectionMatrix*v;
      }`,
    fragmentShader: `
      varying vec2 disc;
      varying vec3 eye;
      void main(){
        float r=length(disc);
        vec2 d=disc/max(.0001,r);
        vec3 a=dFdx(eye),b=dFdy(eye);
        vec2 s=dFdx(disc),t=dFdy(disc);
        vec3 radial=normalize((t.y*d.x-t.x*d.y)*a+(s.x*d.y-s.y*d.x)*b);
        vec3 n=normalize(cross(a,b));
        vec3 h=normalize(normalize(-eye)+normalize(vec3(-.43,.88,.25)));
        float glint=abs(dot(radial,normalize(h-n*dot(n,h))));
        float grain=sin(r*1800.)*.014+sin(r*742.)*.015+sin(r*6000.)*.012;
        float v=.14+.25*pow(glint,4.)+.9*pow(glint,52.)+.13*pow(1.-glint,6.)+grain;
        v*=.78+.22*dot(n,normalize(-eye));
        gl_FragColor=vec4(vec3(.94,.97,1.)*v,1.);
        #include <colorspace_fragment>
      }`,
  });
  function face(p, x, y, z, r, dir = 'z') {
    const disk = mesh(p, new T.CircleGeometry(r, 64), brushed, x, y, z);
    if (dir === 'y') disk.rotation.x = -pi / 2;
    return disk;
  }
  const motion = (o) => {
    o.userData.dynamic = true;
    return o;
  };
  function locate(p, o, x, y, z) {
    p.add(o);
    o.position.set(x, y, z);
    return o;
  }
  const group = (p, x = 0, y = 0, z = 0) => locate(p, new T.Group(), x, y, z);
  const mesh = (p, g, m, x = 0, y = 0, z = 0) => {
    const o = locate(p, new T.Mesh(g, m), x, y, z);
    o.castShadow = !m.transparent;
    o.receiveShadow = true;
    return o;
  };
  const geometry = new Map();
  function cached(id, make) {
    if (!geometry.has(id)) geometry.set(id, make());
    return geometry.get(id);
  }
  function box(p, m, x, y, z, w, h, d, r = 0.32) {
    const g = cached(['box', w, h, d, r].join(), () =>
      r ? new T.RoundedBoxGeometry(w, h, d, 1, Math.min(w, h, d, 2 * r) / 2) : new T.BoxGeometry(w, h, d)
    );
    return mesh(p, g, m, x, y, z);
  }
  function axis(o, dir) {
    if (dir === 'x') o.rotation.z = -pi / 2;
    if (dir === 'z') o.rotation.x = pi / 2;
    return o;
  }
  function lathe(p, m, x, y, z, profile, dir = 'y', N = 48) {
    const g = cached(
      ['l', N, ...profile].join(),
      () =>
        new T.LatheGeometry(
          profile.map(([r, y]) => new T.Vector2(r, y)),
          N
        )
    );
    return axis(mesh(p, g, m, x, y, z), dir);
  }
  function cyl(p, m, x, y, z, r, h, dir = 'y', bevel = 0.18, N = r > 18 ? 80 : r < 3 ? 16 : 36) {
    const a = h / 2,
      b = Math.min(bevel, r * 0.23, a * 0.72);
    if (!b)
      return axis(
        mesh(
          p,
          cached(['c', r, h, N].join(), () => new T.CylinderGeometry(r, r, h, N)),
          m,
          x,
          y,
          z
        ),
        dir
      );
    return lathe(
      p,
      m,
      x,
      y,
      z,
      [
        [0, -a],
        [r - b, -a],
        [r - b, -a],
        [r, -a + b],
        [r, -a + b],
        [r, a - b],
        [r, a - b],
        [r - b, a],
        [r - b, a],
        [0, a],
      ],
      dir,
      N
    );
  }
  function ring(p, m, x, y, z, r, inner, h, dir = 'y') {
    const a = h / 2,
      b = Math.min(0.26, h / 4, (r - inner) / 4);
    return lathe(
      p,
      m,
      x,
      y,
      z,
      [
        [inner, -a + b],
        [inner + b, -a],
        [r - b, -a],
        [r - b, -a],
        [r, -a + b],
        [r, -a + b],
        [r, a - b],
        [r, a - b],
        [r - b, a],
        [r - b, a],
        [inner + b, a],
        [inner, a - b],
        [inner, a - b],
        [inner, -a + b],
      ],
      dir,
      r > 25 ? 96 : 48
    );
  }
  function line(p, m, a, b, r, N = 10) {
    const d = b.clone().sub(a);
    const rod = cyl(p, m, (a.x + b.x) / 2, (a.y + b.y) / 2, (a.z + b.z) / 2, r, d.length(), 'y', 0, N);
    rod.quaternion.setFromUnitVectors(V(0, 1, 0), d.normalize());
    return rod;
  }
  function tube(p, m, points, r, n) {
    return mesh(p, new T.TubeGeometry(new T.CatmullRomCurve3(points), n, r, 10, false), m);
  }
  function plate(p, m, x, y, z, shape, depth, r = 0.2) {
    const g = new T.ExtrudeGeometry(shape, {
      depth: depth - 2 * r,
      bevelSegments: 2,
      bevelThickness: r,
      bevelSize: r,
      curveSegments: 18,
    });
    g.translate(0, 0, r - depth / 2);
    return mesh(p, g, m, x, y, z);
  }
  function screw(p, x, y, z, r = 1.65, dir = 'y', m = steel) {
    const g = axis(group(p, x, y, z), dir);
    cyl(g, m, 0, 0, 0, r, r * 0.44);
    const slot = box(g, ink, 0, r * 0.225, 0, r * 1.77, 0.06, r * 0.24, 0);
    slot.rotation.y = (x + y * 4.32 + z * 0.44) % pi;
    return g;
  }
  function spring(p, x, y, z, r, h, n, dir = 'y') {
    const points = [];
    for (let i = 0; i <= n * 14; i++) {
      const t = i / (n * 14);
      points.push(V(r * Math.cos(n * TAU * t), h * (t - 0.5), r * Math.sin(n * TAU * t)));
    }
    const o = axis(group(p, x, y, z), dir);
    tube(o, steel, points, (h / n) * 0.32, n * 12);
  }
  function knurl(p, m, x, y, z, r, h, dir = 'y', count = 48) {
    const g = axis(group(p, x, y, z), dir);
    cyl(g, m, 0, 0, 0, r, h, 'y', 0.3);
    const s = new T.Shape();
    for (let i = 0; i < count * 2; i++) {
      const a = (i * pi) / count,
        d = i % 2 ? r - 0.14 : r + 0.17;
      s[i ? 'lineTo' : 'moveTo'](Math.cos(a) * d, Math.sin(a) * d);
    }
    const geo = cached(
      ['kn', r, h, count].join(),
      () => new T.ExtrudeGeometry(s, { depth: h - 0.75, bevelEnabled: false })
    );
    mesh(g, geo, m, 0, (h - 0.75) / 2, 0).rotation.x = pi / 2;
    if (m === steel) face(g, 0, h / 2 + 0.012, 0, r - 0.3, 'y');
    return g;
  }
  function texture(w, h, draw) {
    const canvas = document.createElement('canvas');
    canvas.width = w;
    canvas.height = h;
    draw(canvas.getContext('2d'), w, h);
    const t = new T.CanvasTexture(canvas);
    t.colorSpace = T.SRGBColorSpace;
    t.anisotropy = Math.min(8, renderer.capabilities.getMaxAnisotropy());
    return t;
  }
  function decal(p, x, y, z, w, h, t, top = false) {
    const material = metal(0xffffff, 0.52, 0.06, {
      map: t,
      transparent: true,
      depthWrite: false,
      polygonOffset: true,
      polygonOffsetFactor: -1,
    });
    const label = mesh(p, new T.PlaneGeometry(w, h), material, x, y, z);
    if (top) label.rotation.x = -pi / 2;
    return label;
  }
  function print(p, x, y, z, w, h, str) {
    const map = texture(Math.ceil(w * 16), Math.ceil(h * 16), (c, W, H) => {
      c.font = 'bold ' + H * 0.88 + 'px Arial';
      c.textAlign = 'center';
      c.textBaseline = 'middle';
      c.fillStyle = '#eee8d7';
      c.fillText(str, W / 2, H * 0.54, W);
    });
    decal(p, x, y, z, w, h, map);
  }
  // Group fixed surfaces by finish. Keep rotating shafts and counters separate.
  function batch(root) {
    root.updateWorldMatrix(true, true);
    const inv = root.matrixWorld.clone().invert(),
      sets = new Map(),
      keep = [];
    function visit(o) {
      if (o.userData.dynamic) {
        keep.push(o);
        return;
      }
      if (o.isMesh) {
        const g = o.geometry.index ? o.geometry.toNonIndexed() : o.geometry.clone();
        g.applyMatrix4(new T.Matrix4().multiplyMatrices(inv, o.matrixWorld));
        if (!sets.has(o.material)) sets.set(o.material, []);
        sets.get(o.material).push(g);
      }
      o.children.forEach(visit);
    }
    root.children.forEach(visit);
    for (const obj of keep) root.attach(obj);
    for (const obj of [...root.children]) if (!obj.userData.dynamic) root.remove(obj);
    for (const [m, gs] of sets) {
      mesh(root, T.mergeGeometries(gs), m);
      for (const g of gs) g.dispose();
    }
    return root;
  }
  const main = group(scene),
    frame = group(main),
    carriage = group(main, 0, 0, 0);
  const shaft = motion(group(frame, 0, trackR, 0));
  cyl(shaft, chrome, 0, 0, 0, 6.1, 540, 'x');
  // The end wheels drive a common axle. The three narrow tires bear on the balls.
  for (const x of [-pitch, 0, pitch]) {
    cyl(shaft, chrome, x, 0, 0, driverR, 6.5, 'x');
    for (const s of [-1, 1]) cyl(shaft, dark, x + s * 3.4, 0, 0, 7.3, 1.3, 'x');
  }
  for (const s of [-1, 1]) {
    cyl(shaft, steel, s * 258, 0, 0, trackR, 11.4, 'x', 0.65);
    cyl(shaft, dark, s * 252.4, 0, 0, 10, 0.6, 'x');
    cyl(shaft, chrome, s * 251, 0, 0, 8, 2, 'x');
    screw(shaft, s * 250, 6, 0, 1.1, 'y', dark);
  }
  batch(shaft);
  box(frame, black, 0, 15, 82, 536, 21, 6, 0.55);
  box(frame, black, 0, 9, -66, 536, 9, 5);
  for (const s of [-1, 1]) {
    const x = 268 * s;
    // Open side cheeks and polished bent lifting handles
    const outline = new T.Shape();
    outline.moveTo(-85, 4.5);
    outline.lineTo(69, 4.5);
    outline.lineTo(69, 24);
    outline.lineTo(14, 24);
    outline.quadraticCurveTo(10, 24, 10, 30);
    outline.lineTo(10, 71);
    outline.quadraticCurveTo(10, 77, 16, 77);
    outline.lineTo(69, 77);
    outline.lineTo(69, 95);
    outline.lineTo(-96, 95);
    outline.lineTo(-96, 72);
    outline.lineTo(-85, 72);
    outline.closePath();
    const cut = new T.Path();
    cut.moveTo(-79, 25);
    cut.lineTo(-79, 68);
    cut.quadraticCurveTo(-79, 77, -71, 77);
    cut.lineTo(-19, 77);
    cut.quadraticCurveTo(-11, 77, -11, 69);
    cut.lineTo(-11, 29);
    cut.quadraticCurveTo(-11, 21, -19, 21);
    cut.lineTo(-74, 21);
    cut.quadraticCurveTo(-79, 21, -79, 25);
    outline.holes.push(cut);
    plate(frame, black, x, 0, 0, outline, 6).rotation.y = pi / 2;
    cyl(frame, dark, s * 271, 12.38, 0, 8, 2, 'x');
    for (const z of [-58, 60]) {
      cyl(frame, steel, x, 96, z, 4, 3);
      screw(frame, x + s * 3, 84, z, 3, 'x', dark).rotation.z = (-s * pi) / 2;
    }
    const path = [
      [-58, 97],
      [-58, 112],
      [-56, 117],
      [-49, 124],
      [-42, 130],
      [-38, 131],
      [40, 131],
      [44, 130],
      [51, 124],
      [58, 117],
      [60, 112],
      [60, 97],
    ];
    tube(
      frame,
      chrome,
      path.map(([z, y]) => V(x + s * Math.min(15, Math.max(0, y - 113) * 0.85), y, z)),
      3.1,
      65
    );
    cyl(frame, steel, s * 283, 131, 1, 5.75, 76, 'z', 1);
    for (const z of [-38, 40]) mesh(frame, new T.SphereGeometry(5.45, 24, 16), steel, s * 283, 131, z);
    for (const z of [-37, 39]) cyl(frame, chrome, s * 283, 131, z, 5.9, 1.6, 'z');
    // End clamps, wire guides and their fine adjustments
    box(frame, edge, x, 70, 97, 8, 57, 6);
    cyl(frame, steel, x, 102, 90, 3.8, 18);
    box(frame, edge, x, 92, 91, 8, 7, 10);
    for (let j = 0; j < 4; j++) screw(frame, x, 88 + j * 4.4, 100.3, 1.24, 'z');
    for (const y of [45, 73]) screw(frame, x, y, 100.3, 3, 'z', steel);
    cyl(frame, steel, x, 56, 107, 3.1, 17, 'z');
    knurl(frame, steel, x, 56, 116, 5.2, 5, 'z');
    // Internal shaft supports with the two elongated lightening slots.
    const rib = new T.Shape();
    rib.moveTo(-12, 1);
    rib.lineTo(12, 1);
    rib.lineTo(12, 92);
    rib.lineTo(-12, 92);
    rib.closePath();
    const slot = new T.Path();
    slot.absarc(0, 77, 5.3, 0, pi, false);
    slot.absarc(0, 33, 5.3, pi, TAU, false);
    rib.holes.push(slot);
    plate(frame, black, s * 79, 0, 0, rib, 5).rotation.y = pi / 2;
    cyl(frame, dark, s * 79, trackR, 0, 7.2, 6, 'x');
  }
  for (const y of [48, 93]) cyl(frame, chrome, 0, y, 96, 3, 534, 'x');
  // The broad front support rolls freely, without driving a spindle.
  for (const s of [-1, 1]) box(frame, black, s * 21.5, 13, 91, 6, 21, 22, 1);
  const support = motion(group(frame, 0, 12.35, 97));
  cyl(support, chrome, 0, 0, 0, 12.35, 33, 'x', 0.9);
  for (const s of [-1, 1]) cyl(support, steel, s * 17.5, 0, 0, 10.6, 2, 'x');
  batch(support);
  box(frame, black, 0, 92.4, 0, 535, 5.2, 48, 0.5);
  for (const x of [-pitch, 0, pitch]) {
    cyl(frame, black, x, 92.4, 0, 29, 5.22);
    cyl(frame, satin, x, 96, 0, 20, 3);
    cyl(frame, edge, x, 97.8, 0, 19, 1);
    cyl(frame, black, x, 101, 0, 18, 6);
    cyl(frame, satin, x, 88, 0, 21, 4);
    for (let i = 0; i < 6; i++)
      screw(frame, x + 23 * Math.sin((i * pi) / 3), 95, 23 * Math.cos((i * pi) / 3), 1.6, 'y', dark);
    for (const s of [-1, 1]) {
      box(frame, black, x + s * 4, 89, -28, 5, 11, 8);
      cyl(frame, steel, x + s * 8, 87, -30, 1.8, 7, 'x');
    }
  }
  for (const s of [-1, 1]) for (const x of [-264, -80, 80, 264]) screw(frame, x, 95, 18 * s, 2.4, 'y', dark);
  for (const s of [-1, 1]) {
    cyl(frame, black, s * 264, 92.4, 0, 6, 5.23);
    for (const z of [-25, 25]) box(frame, black, s * 263, 92, z, 11, 5, 6);
  }
  print(frame, -232, 92.35, 24.08, 24, 3.65, 'T. van Vark');
  print(frame, -206, 92.35, 24.08, 10, 2.8, 'fecit');
  print(frame, 225, 92.35, 24.08, 37, 3.65, 'Ede     NL     2006');
  const chart = texture(860, 640, (c, w, h) => {
    c.textAlign = 'center';
    c.fillStyle = '#faf1db';
    c.font = '600 55px Arial';
    c.fillText('I', w / 4, 82);
    c.fillText('II', (3 * w) / 4, 82);
    c.fillRect(w / 2 - 2, 26, 4, h - 52);
    for (let i = 0; i < 4; i++)
      for (let j = 0; j < 6; j++) {
        const n = [
          [8, 7, 9, 16, 14, 18],
          ['–', '–', '–', 13, 11, 15],
          [5, 4, 6, 10, 8, 12],
          [2, 1, 3, 4, 2, 6],
        ][i][j];
        c.fillText(n, ((j + 0.5) * w) / 6, 202 + 124 * i);
      }
  });
  box(frame, edge, 225, 95.55, 0, 57, 1.1, 43, 0.3);
  decal(frame, 225, 96.2, 0, 54, 41, chart, true);
  for (const x of [198.5, 251.5]) for (const z of [-19, 19]) screw(frame, x, 96.14, z, 0.98);
  batch(frame);

  // Both decades are engraved around their circumference, including the
  // minor divisions. The upright drum advances via a 100:1 worm drive.
  const graduations = texture(4096, 320, (c, w, h) => {
    c.fillStyle = '#deddd6';
    c.fillRect(0, 0, w, h);
    c.fillStyle = '#1d2022';
    c.textAlign = 'center';
    c.font = 'bold 81px Arial';
    for (let i = 0; i < 100; i++) {
      const x = ((i + 0.5) * w) / 100,
        d = i % 10 === 0 ? 98 : i % 5 === 0 ? 75 : 51;
      c.fillRect(x - 3, 237 - d, 7, d);
      if (i % 10 === 0) c.fillText(i, x, 119);
    }
  });
  const enamel = metal(0xffffff, 0.37, 0.025, { map: graduations });
  function dial(p, x, y, z, dir) {
    const base = axis(group(p, x, y, z), dir);
    const drum = motion(group(base));
    cyl(drum, ivory, 0, 0, 0, 13.4, 16, 'y', 0.95, 62);
    const surface = new T.CylinderGeometry(13.51, 13.51, 13.7, 100, 1, true, -TAU * 0.005);
    mesh(drum, surface, enamel);
    cyl(drum, steel, 0, 8, 0, 5, 0.65);
    face(drum, 0, 8.345, 0, 4.7, 'y');
    cyl(drum, chrome, 0, 8.5, 0, 1.8, 0.85);
    for (const s of [-1, 1]) cyl(drum, dark, 3.8 * s, 8.32, 0, 0.54, 0.12);
    cyl(base, satin, 0, -8.6, 0, 13.2, 1.3);
    box(base, dark, 0, -6, 13.72, 0.8, 6, 0.45);
    box(base, ink, 0, -5, 13.99, 0.48, 6, 0.12, 0);
    // Keep an X or Z mount when flattening the cage.
    base.userData.dynamic = true;
    batch(drum);
    batch(base);
    return drum;
  }
  function pickup(rotor, angle, sign, label) {
    const mount = group(rotor);
    mount.rotation.y = angle;
    const r = ballR + registerR;
    const bracket = new T.Shape();
    bracket.moveTo(-16, -17);
    bracket.lineTo(16, -17);
    bracket.lineTo(16, 16);
    bracket.lineTo(-16, 16);
    bracket.closePath();
    const cut = new T.Path();
    cut.absarc(0, 1, 13, 0, TAU);
    bracket.holes.push(cut);
    plate(mount, black, 0, ballY - 1, r + 5.4, bracket, 3.4, 0.28);
    for (const s of [-1, 1]) {
      box(mount, black, 15 * s, ballY, r, 3.1, 29, 10);
      cyl(mount, steel, s * 16.8, ballY, r, 3.1, 2.1, 'x');
      screw(mount, 14 * s, ballY + 12, r + 7.25, 1.6, 'z');
      screw(mount, 14 * s, ballY - 14, r + 7.25, 1.45, 'z');
    }
    const wheel = motion(group(mount, 0, ballY, r));
    cyl(wheel, chrome, 0, 0, 0, registerR, 6.6, 'x', 0.38, 56);
    cyl(wheel, steel, 0, 0, 0, 3.3, 36, 'x');
    for (const s of [-1, 1]) {
      cyl(wheel, dark, s * 5.45, 0, 0, 5.1, 4.2, 'x');
      cyl(wheel, chrome, s * 8, 0, 0, 4, 0.9, 'x');
    }
    // A transverse wheel spindle, worm, spur, and a pair of white registers.
    cyl(wheel, chrome, sign * 26, 0, 0, 2.35, 20, 'x');
    const thread = [];
    for (let i = 0; i <= 144; i++)
      thread.push(V(sign * (21 + i / 12), 2.7 * Math.cos((i * pi) / 8), 2.7 * Math.sin((i * pi) / 8)));
    tube(wheel, brass, thread, 0.52, 144);
    box(mount, black, 0, 29.3, r - 4, 31, 5.9, 22, 0.55);
    for (const s of [-1, 1]) screw(mount, 12 * s, 32.4, r - 7, 1.3);
    box(mount, black, sign * 29, ballY - 6, r - 12, 31, 3, 22);
    box(mount, black, sign * 35, ballY, r, 3, 13, 9);
    cyl(mount, dark, sign * 31, ballY + 8, r - 12.5, 5.1, 15);
    const gear = motion(group(mount, sign * 31, ballY, r - 12.5));
    knurl(gear, brass, 0, 0, 0, 10, 3.8, 'y', 100);
    cyl(gear, brass, 0, 2, 0, 7.6, 1);
    batch(gear);
    const fine = dial(mount, sign * 46, ballY, r, 'x');
    if (sign < 0) fine.parent.rotation.z = pi / 2;
    const coarse = dial(mount, sign * 31, ballY + 22, r - 12.5, 'y');
    box(mount, satin, 0, ballY - 16.5, r + 7.3, 24, 4.3, 1, 0.1);
    print(mount, 0, ballY - 16.5, r + 7.88, 16, 3.1, label);
    // Preserve this local axis for rotation around the cage.
    motion(mount);
    batch(wheel);
    batch(mount);
    return (angle) => {
      wheel.rotation.x = angle;
      fine.rotation.y = sign * angle;
      gear.rotation.y = coarse.rotation.y = angle / 100;
    };
  }
  function ballUnit(x) {
    const spindle = group(main, x, 0, 0);
    const ball = mesh(spindle, new T.SphereGeometry(ballR, 80, 48), mirror.clone(), 0, ballY, 0);
    const rotor = group(spindle);
    ring(rotor, black, 0, 27, 0, 31, 16, 3.4);
    ring(rotor, edge, 0, 25.25, 0, 22, 15.8, 1.2);
    cyl(rotor, black, 0, 78, 0, 31.5, 3.8);
    cyl(rotor, satin, 0, 83, 0, 17.4, 6.3);
    for (const s of [-1, 1]) {
      const arm = group(rotor);
      arm.rotation.y = s === 1 ? Math.PI : -pi / 2;
      for (const y of [28, 78]) {
        box(arm, black, -7, y, 31, 15, 3.7, 21, 1);
        cyl(arm, black, -7, y, 41, 7.8, 3.7);
        cyl(arm, steel, -7, y, 41, 5.55, 10.4);
        cyl(arm, chrome, -7, y + 5.4, 41, 4.8, 1.1);
        screw(arm, -7, y + 1.5, 24, 1.7);
        cyl(arm, ink, -7, y - 3.1, 46.6, 0.9, 0.16, 'z');
      }
      cyl(arm, steel, -7, 52, 41, 4.35, 46);
    }
    // A spring-loaded third contact preloads the ball against both registers.
    const tension = group(rotor);
    tension.rotation.y = pi * 1.25;
    box(tension, black, 0, 27, 35, 13, 3, 28);
    for (const side of [-1, 1]) {
      box(tension, black, side * 6, 39, 35, 2.5, 24, 19);
      cyl(tension, steel, side * 7.9, ballY, 32.4, 2.5, 2, 'x');
      cyl(tension, steel, side * 7.9, 34, 32, 1.9, 2, 'x');
    }
    const idler = motion(group(tension, 0, ballY, 32.4));
    cyl(idler, chrome, 0, 0, 0, 7, 9, 'x');
    cyl(tension, dark, 0, ballY, 32.4, 2.4, 16, 'x');
    box(tension, black, 0, 45, 43, 14, 2, 11);
    cyl(tension, dark, 0, 36, 43, 2.7, 16);
    spring(tension, 0, 36.3, 43, 4, 15, 8);
    const cos = pickup(rotor, 0, -1, 'SINUS'),
      sin = pickup(rotor, pi / 2, 1, 'COSINUS');
    for (let i = 0; i < 6; i++) screw(rotor, 26 * Math.sin((i * pi) / 3), 28.9, 26 * Math.cos((i * pi) / 3), 1.6);
    motion(tension);
    batch(tension);
    batch(rotor);

    // Grooved spoked pulleys. The engraved banks I and II use the same
    // stack with different effective period lengths.
    const stack = group(spindle),
      col = x < 0 ? 0 : x > 0 ? 2 : 1;
    const radii = [0, 1, 5, 2].map((row, i) => (span / (TAU * settings[row][col])) * (i === 2 ? 2 : 1));
    cyl(stack, satin, 0, 111, 0, 6.65, 25);
    for (let j = 0; j < 4; j++) {
      const r = radii[j],
        y = 106 + 4.6 * j;
      if (j === 0) {
        const rim = r * 0.83;
        ring(stack, black, 0, y, 0, r - 0.5, rim, 3.25);
        const count = col === 1 ? 6 : 5;
        for (let i = 0; i < count; i++) {
          const ray = group(stack);
          ray.rotation.y = (TAU * i) / count + 0.17;
          box(ray, black, 0, y, rim * 0.5, r * 0.124, 3.05, rim + 1, 0.32);
        }
        cyl(stack, black, 0, y, 0, 14.4, 5.5);
      } else cyl(stack, black, 0, y, 0, r - 0.35, 3.9);
      ring(stack, brass, 0, y, 0, r, r - 0.8, 1.65);
      for (const d of [-1, 1]) ring(stack, black, 0, y + 1.34 * d, 0, r + 0.52, r - 1, 1.18);
    }
    cyl(stack, brass, 0, 122, 0, 8, 2);
    cyl(stack, black, 0, 127, 0, 12.4, 8.5);
    cyl(stack, steel, 0, 132.35, 0, 5.3, 2.8);
    face(stack, 0, 133.78, 0, 5, 'y');
    cyl(stack, chrome, 16, 127, 0, 3.2, 12, 'x');
    cyl(stack, ink, 19, 127, 3.1, 1.05, 0.25, 'z');
    box(stack, ink, 8, 129, 0, 10, 5.2, 0.39);
    batch(stack);
    // The bearing stack is continuous through the upper bridge.
    cyl(spindle, satin, 0, 94, 0, 14.2, 20);
    return { radii, spindle, rotor, stack, ball, cos, sin, idler };
  }
  const units = [-pitch, 0, pitch].map(ballUnit);

  // Local reflection probe inside the cage. All three units share the same
  // part geometry. The specular map follows the local cage, independently
  // of the rotation of the polished surface inside it.
  function captureBall() {
    if (!renderer.extensions.has('EXT_color_buffer_float')) return;
    const probe = new T.WebGLCubeRenderTarget(256, { type: T.HalfFloatType });
    const camera = new T.CubeCamera(0.6, 2500, probe);
    camera.position.set(0, ballY, 0);
    const background = scene.background;
    scene.background = scene.environment;
    for (const u of units) u.ball.visible = false;
    camera.update(renderer, scene);
    scene.background = background;
    for (const u of units) {
      u.ball.visible = true;
      u.ball.material.envMap = probe.texture;
      u.ball.material.envMapIntensity = 0.9;
    }
  }

  // Tracing head and two upper guide rollers
  const runners = [],
    guides = [];
  cyl(carriage, black, 0, 48, 96, 9.3, 83, 'x');
  box(carriage, black, 0, 49, 102, 43, 23, 19, 0.65);
  box(carriage, black, 0, 42.5, 122, 28, 8, 35);
  box(carriage, black, 0, 42, 139, 64, 8.2, 19, 1);
  for (const s of [-1, 1]) {
    const x = 17 * s;
    cyl(carriage, steel, x, 54, 118, 3.7, 16, 'z');
    knurl(carriage, steel, x, 54, 126, 6, 6, 'z');
    cyl(carriage, steel, x, 42, 152, 3, 13, 'z');
    knurl(carriage, steel, x, 42, 159, 5.2, 5, 'z');
    box(carriage, black, 5 * s, 74, 103, 7.8, 42, 10);
    box(carriage, edge, 6 * s, 95, 101, 11, 11, 21);
    cyl(carriage, chrome, 13 * s, 94, 105, 4, 10, 'x');
    cyl(carriage, steel, 12 * s, 106, 101.7, 2.15, 30);
    cyl(carriage, dark, 12 * s, 106, 103.84, 1, 0.5, 'z');
    const grip = group(carriage, 32 * s, 42, 139);
    grip.rotation.z = (-s * pi) / 2;
    cyl(grip, steel, 0, 3, 0, 4.1, 8);
    lathe(grip, chrome, 0, 0, 0, [
      [0, 6],
      [5, 6],
      [5.3, 6.5],
      [5.3, 9],
      [4.5, 15],
      [4.3, 20],
      [4.5, 24],
      [5.3, 29],
      [5.3, 31],
      [4.8, 32],
      [0, 32],
    ]);
    const wheel = group(carriage, s * 25, 95, 107);
    runners.push(wheel);
    cyl(wheel, steel, 0, 0, 0, 15.9, 4.8, 'z', 0.38, 64);
    face(carriage, s * 25, 95, 109.48, 15.46);
    cyl(wheel, chrome, 0, 0, 2.37, 9.5, 0.4, 'z');
    face(carriage, s * 25, 95, 109.6, 9.18);
    for (const r of [3.7, 5.4, 8.5, 13, 15.15]) ring(wheel, dark, 0, 0, 2.62, r, r - 0.21, 0.17, 'z');
    cyl(wheel, steel, 0, 0, 2.8, 3.4, 1.2, 'z');
    cyl(wheel, dark, 0, 0, -7, 4, 11, 'z');
    batch(wheel);
    const pulley = group(main, s * 268, 0, 90);
    guides.push(pulley);
    cyl(pulley, steel, 0, 115, 0, 14, 21, 'y', 0.45);
    for (const y of [103.9, 126.1]) cyl(pulley, chrome, 0, y, 0, 15, 1.4);
    cyl(pulley, steel, 0, 127.6, 0, 13, 2.2);
    face(pulley, 0, 128.77, 0, 12.6, 'y');
    cyl(pulley, dark, 0, 128.8, 0, 4, 0.44);
    screw(pulley, 0, 129, 0, 2);
    batch(pulley);
  }
  box(carriage, satin, 0, 92, 88, 57, 9, 7);
  spring(carriage, 0, 94, 82, 2.3, 43, 26, 'x');
  cyl(carriage, steel, 0, 105, 111, 2, 24);
  knurl(carriage, steel, 0, 117, 111, 4.4, 4);
  knurl(carriage, black, 0, 49, 139, 10.4, 7, 'y', 64);
  cyl(carriage, steel, 0, 55, 139, 2.3, 12);
  cyl(carriage, chrome, 0, 61.2, 139, 4.7, 2);
  cyl(carriage, black, 0, 32, 139, 4.9, 15);
  cyl(carriage, steel, 0, 21, 139, 2.9, 8);
  ring(carriage, dark, 0, 17, 139, 3.15, 2, 0.8);
  lathe(carriage, chrome, 0, 0, 139, [
    [0, 0],
    [0.44, 2],
    [2, 13],
    [2, 17],
    [0, 17],
  ]);
  batch(carriage);
  // One continuous cord, with tangent spans between the three steps
  // and a full wrap around each of them. The front run is fixed to the slide.
  const cord = group(main);
  function rig(bank) {
    for (const child of [...cord.children]) {
      cord.remove(child);
      child.geometry.dispose();
    }
    const step = [0, 1, 3, 0, 1, 2, 3][bank],
      height = 106 + 4.6 * step;
    const axes = [[-268, 90, 14], ...units.map((u) => [u.spindle.position.x, 0, u.radii[step]]), [268, 90, 14]];
    for (let i = 0; i < axes.length; i++) {
      const [x, z, r] = axes[i],
        [X, Z, R] = axes[(i + 1) % axes.length];
      const a = Math.atan2(Z - z, X - x) - pi / 2 + Math.asin((R - r) / Math.hypot(X - x, Z - z));
      const c = Math.cos(a),
        s = Math.sin(a);
      line(cord, wire, V(x + c * r, height, z + s * r), V(X + c * R, height, Z + s * R), 0.255);
    }
    for (const [x, z, r] of axes) {
      const hoop = mesh(cord, new T.TorusGeometry(r, 0.255, 6, 100), wire, x, height, z);
      hoop.rotation.x = pi / 2;
    }
  }
  rig(0);

  // A soft contact shadow under each bearing helps show the three support points.
  const blur = texture(256, 256, (c, w, h) => {
    const g = c.createRadialGradient(128, 128, 0, 128, 128, 128);
    for (const [x, a] of [
      [0, 1],
      [0.24, 0.82],
      [0.54, 0.34],
      [0.78, 0.09],
      [1, 0],
    ])
      g.addColorStop(x, 'rgba(28,19,10,' + a + ')');
    c.fillStyle = g;
    c.fillRect(0, 0, w, h);
  });
  function shadow(x, z, w, d, a) {
    const m = new T.MeshBasicMaterial({ map: blur, transparent: true, opacity: a, depthWrite: false });
    const o = mesh(main, new T.PlaneGeometry(w, d), m, x, 0.36, z);
    o.rotation.x = -pi / 2;
    o.receiveShadow = false;
    o.renderOrder = 2;
  }
  shadow(0, 9, 830, 300, 0.37);
  for (const x of [-258, 258, 0]) {
    const z = x ? 0 : 97;
    shadow(x, z, x ? 62 : 93, 46, 0.55);
    shadow(x, z, x ? 34 : 73, 12, 0.69);
  }
  for (const x of [-pitch, 0, pitch]) shadow(x, 0, 168, 143, 0.26);
  for (let i = -5; i <= 5; i++) shadow(i * 48, 82, 160, 40, 0.16);
  // A removable centre spindle, as in the assembly photographs. Keep
  // enough of the drive shaft in the inspection view to show the contact.
  const cutaway = group(main);
  cyl(cutaway, chrome, 0, trackR, 0, 6.1, 129, 'x');
  cyl(cutaway, chrome, 0, trackR, 0, driverR, 6.5, 'x');
  for (const s of [-1, 1]) {
    cyl(cutaway, steel, s * 59, trackR, 0, trackR, 10, 'x');
    cyl(cutaway, dark, s * 52, trackR, 0, 8, 4, 'x');
    cyl(cutaway, dark, s * 3.4, trackR, 0, 7.3, 1.3, 'x');
  }
  cyl(cutaway, black, 0, 94, 0, 18, 18);
  ring(cutaway, edge, 0, 98, 0, 19, 16, 2);
  batch(cutaway);
  cutaway.visible = false;
  captureBall();
  // The removable 10-inch moment-planimeter arm, clamp and setting pin
  // lie beside the paper in the March 2007 photographs (DSC01343).
  // Keep the entire kit left of the handles (x = -289) throughout a trace.
  const accessory = group(scene, -395, 0, -117);
  const blade = new T.Shape();
  blade.moveTo(-16, -11);
  blade.lineTo(16, -11);
  blade.lineTo(16, 223);
  blade.lineTo(-16, 223);
  blade.closePath();
  for (const s of [-1, 1]) {
    const bore = new T.Path();
    bore.absarc(11 * s, -5, 3.35, 0, TAU);
    blade.holes.push(bore);
  }
  plate(accessory, black, 0, 4.7, 0, blade, 2.4).rotation.x = pi / 2;
  for (const z of [1, 193]) box(accessory, satin, 0, 1.8, z, 29, 3.3, 9);
  cyl(accessory, satin, 0, 12, 0, 5, 15);
  cyl(accessory, steel, 0, 22, 0, 2.3, 11);
  cyl(accessory, chrome, 0, 28, 0, 5.1, 10);
  cyl(accessory, ink, 0, 28, 5.1, 1.4, 0.15, 'z');
  box(accessory, black, 0, 5.35, 227, 32, 8, 30);
  for (const r of [17, 19]) ring(accessory, black, 0, r === 19 ? 5 : 9, 254, r, 10, r === 19 ? 4 : 6);
  ring(accessory, edge, 0, 12, 254, 13, 10, 0.85);
  ring(accessory, satin, 0, 3, 254, 16, 10, 5);
  for (const s of [-1, 1]) box(accessory, satin, s * 13, 5, 244, 6, 8, 16);
  cyl(accessory, dark, 0, 9, 204, 6.6, 6);
  cyl(accessory, chrome, 0, 15, 204, 4.6, 7);
  cyl(accessory, ink, 0, 15, 208.65, 1.4, 0.17, 'z');
  cyl(accessory, chrome, 0, 20, 232, 3.3, 25);
  const thumb = group(accessory, 0, 34, 232);
  thumb.rotation.x = -0.26;
  cyl(thumb, chrome, 0, 0, 0, 9.3, 1.7);
  face(thumb, 0, 0.91, 0, 8.85, 'y');

  const clamp = group(accessory, 55, 0, 185);
  for (const s of [-1, 1]) {
    box(clamp, black, 5 * s, 4, 0, 7, 8, 45, 1.3);
    for (const z of [-14, 14]) {
      cyl(clamp, dark, 5 * s, 8, z, 2.6, 0.6);
      screw(clamp, 5 * s, 8.32, z, 1.7);
    }
  }
  const screwHeight = 5.7 + 0.17; // Include the knurl ridges resting on the table.
  cyl(clamp, steel, -1, screwHeight, 0, 2.1, 48, 'x');
  knurl(clamp, steel, 24, screwHeight, 0, 5.7, 3.4, 'x');

  const pin = group(accessory, 55, 2, 61);
  tube(accessory, ink, [V(16, 5, 55), V(26, 2, 51), V(43, 1, 52), pin.position], 0.7, 26);
  cyl(pin, steel, 0, 0, 23, 1.2, 62, 'z');
  for (let i = 0; i < 10; i++) cyl(pin, chrome, 0, 0, 1 + 4.8 * i, 2, 3.75, 'z', 0.6);
  batch(accessory);
  accessory.visible = false;

  // Rotations about the drive shaft and the vertical spindle do not
  // commute. Cache the product of successive incremental rotations so
  // seeking and playing give the same physical orientation at the tip.
  const paths = new WeakMap(),
    next = new T.Quaternion();
  function rollBall(ball, p, n) {
    if (!paths.has(p.curve)) paths.set(p.curve, []);
    const cache = paths.get(p.curve);
    if (!cache[n]) {
      const rotations = new Float32Array(4 * p.curve.length),
        q = new T.Quaternion();
      const direction = V(0, 0, 0),
        dq = new T.Quaternion();
      q.toArray(rotations);
      for (let j = 1; j < p.curve.length; j++) {
        const a = p.curve[j - 1],
          b = p.curve[j];
        direction.set(((b.y - a.y) * driverR) / (trackR * ballR), (b.u - a.u) * TAU * n, 0);
        const angle = direction.length();
        dq.setFromAxisAngle(direction.normalize(), angle);
        q.premultiply(dq)
          .normalize()
          .toArray(rotations, j * 4);
      }
      cache[n] = rotations;
    }
    const rotations = cache[n],
      j = 4 * p.index;
    ball.quaternion.fromArray(rotations, j).slerp(next.fromArray(rotations, j + 4), p.fraction);
  }
  let currentBank = 0;
  function update(p, bank, startY, isolated = false) {
    if (bank !== currentBank) {
      rig(bank);
      currentBank = bank;
    }
    const dx = p.u * span,
      dz = startY - p.y;
    main.position.z = isolated ? -280 : -offset - p.y;
    for (const child of main.children)
      child.visible = isolated ? child === units[1].spindle || child === cutaway : child !== cutaway;
    carriage.position.x = dx - span / 2;
    shaft.rotation.x = dz / trackR;
    support.rotation.x = dz / 12.35;
    for (const guide of guides) guide.rotation.y = (dx / 14) * (bank >= 3 ? 2 : 1);
    for (const roller of runners) roller.rotation.z = -dx / 15.9;
    units.forEach((unit, i) => {
      const n = settings[bank][i],
        spin = n * TAU * p.u,
        read = p.measure(n);
      unit.stack.rotation.y = unit.rotor.rotation.y = spin;
      rollBall(unit.ball, p, n);
      const scale = (pi * n * driverR) / (trackR * registerR);
      unit.cos(-read.b * scale);
      unit.sin(-read.a * scale);
      unit.idler.rotation.x = ((read.b - read.a) * scale * registerR) / (7 * Math.SQRT2);
      unit.ball.material.envMapRotation.y = spin;
    });
  }
  return { update, offset, pitch, ballY, main, carriage, units, accessory };
}
