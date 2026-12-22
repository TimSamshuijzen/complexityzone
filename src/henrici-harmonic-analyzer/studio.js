function makeStudio(T, canvas) {
  const renderer = new T.WebGLRenderer({
    canvas,
    antialias: true,
    alpha: false,
    powerPreference: 'high-performance',
  });
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = T.PCFShadowMap;
  const scene = new T.Scene(),
    camera = new T.PerspectiveCamera(24, 1, 8, 9000);
  scene.background = new T.Color();
  // A small procedural reflection studio. Separate bright cards, window bars
  // and a dark horizon keep the turned steel legible at grazing angles.
  const W = 512,
    H = 256,
    pixels = new Uint16Array(W * H * 4);
  for (let j = 0; j < H; j++)
    for (let i = 0; i < W; i++) {
      const u = i / W,
        v = j / H,
        ix = (i + j * W) * 4;
      let f = v < 0.44 ? 0.58 : v < 0.58 ? 0.065 : v < 0.79 ? 0.42 : 0.86;
      if (v < 0.44) {
        f *= 0.11 + 0.76 * (1 - v / 0.44);
        if (v < 0.405) f *= 1 + 0.31 * Math.cos(u * 29 + v * 5);
        if (v > 0.31 && v < 0.35) f *= 0.18;
        if (v > 0.372 && v < 0.436 && (u < 0.18 || u > 0.68)) f = 0.035;
      }
      if (v > 0.47 && v < 0.78 && ((u > 0.06 && u < 0.22) || (u > 0.58 && u < 0.68) || (u > 0.8 && u < 0.97)))
        f = 0.025;
      if (v > 0.51 && v < 0.76 && ((u > 0.12 && u < 0.2) || (u > 0.65 && u < 0.72) || (u > 0.925 && u < 0.95)))
        f = 4.8;
      if (
        v > 0.36 &&
        v < 0.55 &&
        ((u > 0.32 && u < 0.334) || (u > 0.876 && u < 0.885) || (u > 0.01 && u < 0.04))
      )
        f = 3;
      if (v > 0.49 && v < 0.85 && ((u > 0.385 && u < 0.425) || (u > 0.56 && u < 0.575))) f = 6;
      if (v > 0.747 && v < 0.815 && u < 0.55) f = 4.8;
      if (v > 0.82 && v < 0.88) f = 0.03;
      if (v > 0.57 && v < 0.604 && u > 0.69) f = 1.6;
      const warm = u < 0.5 || v < 0.45;
      [f * (warm ? 1.06 : 0.84), f, f * (warm ? 0.9 : 1.13), 1].forEach(
        (a, k) => (pixels[ix + k] = T.DataUtils.toHalfFloat(a))
      );
    }
  const studio = new T.DataTexture(pixels, W, H, undefined, T.HalfFloatType);
  studio.mapping = T.EquirectangularReflectionMapping;
  studio.needsUpdate = true;
  scene.environment = studio;
  scene.environmentIntensity = 0.52;
  scene.add(new T.HemisphereLight(0xfffcf6, 0xe3d8c6, 0.28));
  const key = new T.DirectionalLight(0xfff6e8, 1.8);
  key.position.set(-360, 740, 290);
  key.castShadow = true;
  Object.assign(key.shadow.camera, { left: -432, right: 432, top: 410, bottom: -410, near: 50, far: 1700 });
  key.shadow.mapSize.set(2048, 2048);
  key.shadow.normalBias = 0.28;
  key.shadow.bias = -0.00015;
  key.shadow.radius = 7;
  key.shadow.intensity = 0.9;
  scene.add(key);
  scene.add(key.target);
  const rim = new T.DirectionalLight(0xe5efff, 0.74);
  rim.position.set(80, 240, -360);
  scene.add(rim);
  const V = (x, y, z) => new T.Vector3(x, y, z);
  function flat(w, d, y, m) {
    const obj = new T.Mesh(new T.PlaneGeometry(w, d), m);
    obj.rotation.x = -Math.PI / 2;
    obj.position.y = y;
    obj.receiveShadow = true;
    scene.add(obj);
    return obj;
  }
  // Seamless matte drafting surface. A quiet grain and a pool of diffuse light.
  const tabletop = document.createElement('canvas');
  tabletop.width = tabletop.height = 1536;
  const ctx = tabletop.getContext('2d'),
    im = ctx.createImageData(1536, 1536);
  for (let i = 0; i < im.data.length; i += 4) {
    const x = (((i / 4) % 1536) - 655) / 465,
      y = (Math.floor(i / 6144) - 748) / 555;
    const d = Math.min(1, Math.hypot(x, y));
    const a = 208 + 27 * Math.cos((d * Math.PI) / 2) ** 2 + (Math.random() - 0.5) * 4 * (1 - d);
    im.data.set([a + 3, a + 2, a - 3, 255], i);
  }
  ctx.putImageData(im, 0, 0);
  const map = new T.CanvasTexture(tabletop);
  map.colorSpace = T.SRGBColorSpace;
  map.repeat.set(10, 10);
  map.offset.set(-4.5, -4.5);
  const table = flat(16500, 16500, -0.55, new T.MeshBasicMaterial({ map }));
  const shadows = makeTableShadows(T, renderer, scene, key, map.minFilter);
  flat(1024, 768, -0.46, shadows.material).position.z = -128;
  const pageStart = scene.children.length;
  const paper = sheet();
  const paperParts = scene.children.slice(pageStart);
  function sheet() {
    const width = 460,
      height = 238,
      span = Analyzer.span;
    const card = document.createElement('canvas');
    card.width = width * 6;
    card.height = height * 6;
    const c = card.getContext('2d');
    const page = new T.CanvasTexture(card);
    page.colorSpace = T.SRGBColorSpace;
    page.anisotropy = Math.min(8, renderer.capabilities.getMaxAnisotropy());
    flat(width, height, 0.015, new T.MeshBasicMaterial({ map: page }));
    flat(width, height, 0.035, shadows.material);
    const edge = new T.Mesh(
      new T.BoxGeometry(width, 0.36, height),
      new T.MeshBasicMaterial({ color: 0xb6b1a6 })
    );
    edge.position.y = -0.2;
    scene.add(edge);
    const shade = document.createElement('canvas');
    shade.width = 1024;
    shade.height = 540;
    const sh = shade.getContext('2d');
    sh.shadowColor = '#492f1b';
    sh.shadowBlur = 9;
    sh.shadowOffsetY = 3;
    sh.shadowOffsetX = 4;
    sh.fillRect(22, 17, 980, 506);
    flat(
      481,
      254,
      -0.33,
      new T.MeshBasicMaterial({
        map: new T.CanvasTexture(shade),
        transparent: true,
        opacity: 0.28,
        depthWrite: false,
      })
    );
    // The reconstructed line sits above both the printed template and
    // the red trail, so matching parts of the two curves remain visible.
    const film = card.cloneNode(),
      pen = film.getContext('2d');
    const ink = new T.CanvasTexture(film);
    ink.colorSpace = T.SRGBColorSpace;
    ink.anisotropy = page.anisotropy;
    const comparison = flat(
      width,
      height,
      0.22,
      new T.MeshBasicMaterial({ map: ink, transparent: true, depthWrite: false })
    );
    comparison.renderOrder = 3;
    const path = new T.Mesh(
      new T.BufferGeometry(),
      new T.MeshBasicMaterial({ color: 0xe34219, side: T.DoubleSide })
    );
    scene.add(path);
    const tip = new T.Mesh(new T.RingGeometry(3.1, 4.35, 48), path.material);
    tip.rotation.x = -Math.PI / 2;
    scene.add(tip);
    const dot = new T.Mesh(new T.CircleGeometry(1.7, 32), path.material);
    dot.rotation.x = -Math.PI / 2;
    scene.add(dot);
    let photo = false,
      previous;
    function draw(data, readings, overlay) {
      previous = [data, readings, overlay];
      c.setTransform(6, 0, 0, 6, width * 3, height * 3);
      c.fillStyle = photo ? '#fdfdff' : '#fffcf5';
      c.fillRect(-width / 2, -height / 2, width, height);
      const line = (x, y, a, b, w, col) => {
        c.beginPath();
        c.moveTo(x, y);
        c.lineTo(a, b);
        c.lineWidth = w;
        c.strokeStyle = col;
        c.stroke();
      };
      if (!photo) {
        for (let i = -20; i <= 20; i++)
          line(i * 10.5, -100, i * 10.5, 100, i % 5 ? 0.21 : 0.35, i % 5 ? '#dfdfd9' : '#c6cdcb');
        for (let i = -10; i <= 10; i++)
          line(-210, i * 10, 210, i * 10, i % 5 ? 0.21 : 0.35, i % 5 ? '#dfdfd9' : '#c6cdcb');
        line(-214, 0, 215, 0, 0.53, '#797f80');
        line(-210, -100, -210, 100, 0.53, '#797f80');
        c.font = '5px Consolas, monospace';
        c.textAlign = 'center';
        c.fillStyle = '#717575';
        for (let i = -20; i <= 20; i++) {
          const d = i % 5 ? 1.4 : 2.5;
          line(i * 10.5, -d, i * 10.5, d, 0.43, '#737770');
          if (i % 5 === 0) c.fillText((i + 20) * 9 + '°', i * 10.5, 110);
        }
        for (let i = -10; i <= 10; i++) {
          if (i % 5 === 0 && i !== 0) c.fillText(-i * 10, -220, i * 10 + 1.6);
          line(-211.4, i * 10, -208.6, i * 10, 0.46, '#737770');
        }
      } else {
        line(-210, 0, 210, 0, 0.52, '#443e42');
        line(-210, -100, -210, 110, 0.52, '#443e42');
      }
      c.beginPath();
      for (const q of data.curve) c.lineTo((q.u - 0.5) * span, -q.y);
      c.strokeStyle = '#25394a';
      c.lineJoin = 'round';
      c.lineWidth = photo ? 0.7 : 1.36;
      c.stroke();
      comparison.material.visible = overlay;
      if (overlay) {
        pen.setTransform(6, 0, 0, 6, width * 3, height * 3);
        pen.clearRect(-width / 2, -height / 2, width, height);
        pen.beginPath();
        for (let i = 0; i <= 1200; i++) {
          const a = (i / 1200) * Analyzer.TAU;
          const val = readings.reduce(
            (v, r) => v + r.a * Math.cos(r.n * a) + r.b * Math.sin(r.n * a),
            data.mean
          );
          pen.lineTo((i / 1200 - 0.5) * span, -val);
        }
        pen.strokeStyle = '#007c76';
        pen.lineWidth = 1.6;
        pen.setLineDash([4, 2]);
        pen.stroke();
        ink.needsUpdate = true;
      }
      page.needsUpdate = true;
      const coords = [],
        idx = [];

      for (let i = 0; i < data.curve.length; i++) {
        const q = data.curve[i],
          x = (q.u - 0.5) * span;
        const before = data.curve[Math.max(i - 1, 0)],
          after = data.curve[Math.min(i + 1, data.curve.length - 1)];
        const a = Math.atan2(before.y - after.y, span * (after.u - before.u));
        const dx = 1.08 * Math.sin(a),
          dz = 1.08 * Math.cos(a);
        coords.push(x + dx, 0.16, -q.y - dz, x - dx, 0.16, -q.y + dz);
        const j = i * 2;
        if (i) idx.push(j - 2, j - 1, j, j, j - 1, j + 1);
      }
      path.geometry.dispose();
      path.geometry = new T.BufferGeometry();
      path.geometry.setAttribute('position', new T.Float32BufferAttribute(coords, 3));
      path.geometry.setIndex(idx);
    }
    function mark(p) {
      path.geometry.setDrawRange(0, (p.index + Math.round(p.fraction)) * 6);
      tip.position.set((p.u - 0.5) * span, 0.25, -p.y);
      dot.position.copy(tip.position);
    }
    return {
      draw,
      mark,
      mode(value, visible) {
        for (const obj of paperParts) obj.visible = visible;
        path.visible = dot.visible = tip.visible = visible && !value;
        if (photo === value) return;
        photo = value;
        if (previous) draw(...previous);
      },
    };
  }
  const model = makeInstrument(T, scene, renderer);
  const target = V(0, 0, 0);
  const defaultView = '2007 setup';
  const views = {
    Overview: [0.138, 0.505, 0, 0, -1, 1.022],
    Front: [0, 0.178, 0, 55, 0, 0.93],
    Overhead: [0, 1.569, 0, 0, -1, 1.29],
    Rear: [Math.PI, 0.28, 0, 53, 0, 0.91],
    Tracer: [0.19, 0.29, 0, 56, model.offset - 18, 0.435],
    Integrator: [2.15, 0.26, 0, 66, 0, 0.515],
    Pulleys: [0.04, 0.968, 0, 100, 0, 0.91],
    '2007 setup': [0.145, 0.595, -40, 24, 0, 1.155],
  };
  let width,
    height,
    homeDistance,
    az,
    el,
    zoom,
    pan = V(0, 0, 0),
    view,
    transition;
  function setView(name, instant = false) {
    const def = views[name];
    view = name;
    document.body.classList.toggle('detail', name !== 'Overview');
    const setup = name === '2007 setup';
    model.accessory.visible = setup;
    paper.mode(setup, name !== 'Integrator');
    table.material.color.set(setup ? 0x087fb6 : 0xffffff);
    // Continue the tabletop's outermost texel beyond the camera's far plane.
    scene.background.set(0xd3d2cd).multiply(table.material.color);
    transition = instant ? null : { from: [az, el, zoom], pos: target.clone(), time: performance.now() };
    pan.set(0, 0, 0);
    if (instant) {
      az = def[0];
      el = def[1];
      zoom = def[5];
    }
  }
  setView(defaultView, true);
  function resize() {
    width = canvas.clientWidth;
    height = canvas.clientHeight;
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2, Math.sqrt(4.5e6 / width / height)));
    renderer.setSize(width, height, false);
    camera.aspect = width / height;
    // Keep both the paper and the lifting handles inside the work area.
    const short = height <= 580,
      mobile = width <= 760;
    const portrait = width < height * 0.79;
    if (views.Overview[1] === el) el = portrait ? 0.76 : 0.505;
    views.Overview[1] = portrait ? 0.76 : 0.505;
    const readings = !document.getElementById('readout').hidden;
    const panelWidth = readings && !mobile ? 354 : 0;
    const availableWidth = width - panelWidth;
    const safeTop = short ? 61 : mobile ? 120 : Math.max(108, width * 0.042 + height * 0.038 + 23);
    const safeBottom = short ? 70 : mobile ? (readings ? 480 : 192) : 140;
    const free = Math.max(height - safeTop - safeBottom, height * (readings && mobile ? 0.3 : 0.49));
    const hh = Math.max(
      600 / ((availableWidth / height) * (mobile ? 0.94 : 0.82)),
      ((mobile ? 362 : 323) * height) / free
    );
    homeDistance = (hh * 0.5) / Math.tan((camera.fov * Math.PI) / 360);
    camera.setViewOffset(width, height, panelWidth / 2, (safeBottom - safeTop) / 2, width, height);
    camera.updateProjectionMatrix();
  }
  const ray = new T.Raycaster(),
    plane = new T.Plane(V(0, 1, 0), 0);
  function surface(x, y) {
    ray.setFromCamera({ x: (x / width) * 2 - 1, y: 1 - (y / height) * 2 }, camera);
    return ray.ray.intersectPlane(plane, V(0, 0, 0));
  }
  // Select in screen pixels so foreshortening, steep slopes and the vertical
  // strokes of a square wave do not make points harder to reach.
  const projected = V(0, 0, 0);
  function hitCurve(x, y, data, radius) {
    if (!['Overview', 'Overhead', '2007 setup'].includes(view)) return null;
    let best = radius * radius,
      at = null;
    for (const q of data.curve) {
      if (-q.y < model.main.position.z + 64) continue;
      projected.set((q.u - 0.5) * Analyzer.span, 0.1, -q.y).project(camera);
      if (projected.z < -1 || projected.z > 1) continue;
      const dx = (projected.x + 1) * width * 0.5 - x,
        dy = (1 - projected.y) * height * 0.5 - y;
      const d = dx * dx + dy * dy;
      if (d < best) {
        best = d;
        at = q.distance / data.distance;
      }
    }
    return at;
  }
  function hitTracer(x, y) {
    ray.setFromCamera({ x: (x / width) * 2 - 1, y: 1 - (y / height) * 2 }, camera);
    if (view === 'Integrator') return false;
    if (ray.intersectObject(model.carriage, true).length) return true;
    const point = model.carriage.localToWorld(V(0, 0, model.offset)).project(camera);
    return Math.hypot(((point.x + 1) * width) / 2 - x, ((1 - point.y) * height) / 2 - y) < 18;
  }
  function orbit(dx, dy) {
    transition = null;
    az -= (dx * 4) / height;
    el = Math.max(0.035, Math.min(1.57, el + (dy * 3.1) / height));
  }
  function dolly(ratio) {
    transition = null;
    zoom = Math.max(0.087, Math.min(2.2, zoom * ratio));
  }
  function move(dx, dy) {
    transition = null;
    const scale = (homeDistance * zoom * 2 * Math.tan((camera.fov * Math.PI) / 360)) / height;
    pan.add(V(-dx * scale, dy * scale, 0).applyQuaternion(camera.quaternion));
    pan.clampLength(0, 400);
  }
  function render(now, p, bank, y0) {
    const [a, e, x, y, z, k] = views[view];
    model.update(p, bank, y0, view === 'Integrator');
    paper.mark(p);

    const overview = view === 'Overview',
      plan = view === 'Overhead';
    const center = V(
      view === 'Tracer' ? model.carriage.position.x : x,
      y,
      (overview ? -91 : plan ? -90 - p.y * 0.48 : view === '2007 setup' ? -82 : model.main.position.z) + z
    );
    if (overview) {
      center.z += Math.min(0, -p.y + 55) * 0.56;
      center.y = 32;
    }
    if (transition) {
      const t = Math.min(1, Math.max(0, now - transition.time) / 640);
      const f = t * t * (3 - 2 * t);
      const [A, E, K] = transition.from;
      az = A + Math.atan2(Math.sin(a - A), Math.cos(a - A)) * f;
      el = E + (e - E) * f;
      zoom = K + (k - K) * f;
      center.lerp(transition.pos, 1 - f);
      if (t === 1) transition = null;
    }
    target.copy(center).add(pan);
    const compact = width < height * 0.81;
    const d =
      homeDistance * zoom * (compact && view === 'Tracer' ? 0.81 : compact && view === 'Integrator' ? 0.66 : 1);
    camera.near = Math.max(4, d - 755);
    camera.far = Math.max(3000, d + 5200);
    camera.updateProjectionMatrix();
    camera.position
      .set(Math.sin(az) * Math.cos(el) * d, Math.sin(el) * d, Math.cos(az) * Math.cos(el) * d)
      .add(target);
    camera.lookAt(target);
    camera.updateMatrixWorld();
    key.target.position.z = model.main.position.z;
    key.position.z = key.target.position.z + 290;
    shadows.update(model, p, bank, view);
    finish.draw();
    return !!transition;
  }
  // Some mobile GPUs cannot render to multisampled floating point buffers.
  const advanced = renderer.extensions.has('EXT_color_buffer_float');
  const finish = advanced
    ? makeFinish(T, renderer, scene, camera)
    : { draw: () => renderer.render(scene, camera) };
  resize();
  return {
    resize,
    render,
    draw: paper.draw,
    defaultView,
    get view() {
      return view;
    },
    views: Object.keys(views),
    setView,
    orbit,
    dolly,
    move,
    surface,
    hitCurve,
    hitTracer,
  };
}

// Project the real underside onto the desk along the key light. Distances
// and blur widths are in the plane of the desk, independent of the viewer.
function makeTableShadows(T, renderer, scene, key, minFilter) {
  const camera = new T.OrthographicCamera(-512, 512, 384, -384, 1, 260);
  camera.position.set(0, -50, 0);
  camera.up.set(0, 0, 1);
  camera.lookAt(0, 0, 0);
  camera.layers.set(1);
  const worldToMask = new T.Matrix4();
  const target = new T.WebGLRenderTarget(1536, 1152, { generateMipmaps: true, minFilter });
  const heightMap = new T.ShaderMaterial({
    side: T.DoubleSide,
    uniforms: {
      slope: { value: new T.Vector2(key.position.x, key.position.z).divideScalar(key.position.y) },
    },
    vertexShader: `
      uniform vec2 slope;
      varying float height;
      void main(){
        vec4 p=modelMatrix*vec4(position,1.);
        height=p.y;
        // Blend from overhead contact at the rollers to directional light above.
        p.xz-=slope*height*smoothstep(0.,24.,height);
        gl_Position=projectionMatrix*viewMatrix*p;
      }`,
    fragmentShader: `
      varying float height;
      void main(){
        // The lowest surface wins the depth test. Near contacts contribute
        // to all three scales, high parts only to the broad penumbra.
        gl_FragColor=vec4(exp(-max(height,0.)/vec2(2.4,17.)),1.,1.);
      }`,
  });
  const material = new T.ShaderMaterial({
    transparent: true,
    depthWrite: false,
    uniforms: { mask: { value: target.texture }, worldToMask: { value: worldToMask } },
    vertexShader: `
      uniform mat4 worldToMask;
      varying vec2 uvDesk;
      void main(){
        vec4 p=modelMatrix*vec4(position,1.);
        uvDesk=(worldToMask*p).xy*.5+.5;
        gl_Position=projectionMatrix*viewMatrix*p;
      }`,
    fragmentShader: `
      uniform sampler2D mask;
      varying vec2 uvDesk;
      // A separable tent at each scale. Bilinear taps also integrate
      // neighbouring texels, without a randomly rotated sampling pattern.
      vec3 soften(float level){
        vec2 d=1.25*exp2(level)/vec2(textureSize(mask,0));
        vec3 sum=vec3(0.);
        for(int y=-1;y<=1;y++) for(int x=-1;x<=1;x++){
          float w=(x==0 ? .5 : .25)*(y==0 ? .5 : .25);
          sum+=w*textureLod(mask,uvDesk+vec2(x,y)*d,level).rgb;
        }
        return sum;
      }
      void main(){
        vec3 layers=vec3(soften(0.).r,soften(2.55).g,soften(4.).b);
        float shade=dot(layers,vec3(.73,.88,.46));
        // Blend in the framebuffer's colour space, including the sRGB fallback.
        float light=linearToOutputTexel(vec4(vec3(exp(-shade)),1.)).r;
        gl_FragColor=vec4(0.,0.,0.,1.-light);
      }`,
  });
  const black = new T.Color(0);
  function caster(o) {
    if (o.castShadow) o.layers.enable(1);
  }
  let lastPose;
  function update(model, p, bank, view) {
    // Orbiting and zooming need no new shadow pass.
    const pose = [p.u, p.y, bank, view === 'Integrator', model.accessory.visible];
    if (lastPose && pose.every((v, i) => v === lastPose[i])) return;
    // Keep texels aligned with the frame as it rolls along the paper.
    camera.position.z = model.main.position.z + 80;
    camera.updateMatrixWorld();
    worldToMask.multiplyMatrices(camera.projectionMatrix, camera.matrixWorldInverse);
    model.main.traverseVisible(caster);
    model.accessory.traverseVisible(caster);
    const background = scene.background;
    try {
      scene.background = black;
      scene.overrideMaterial = heightMap;
      renderer.setRenderTarget(target);
      renderer.render(scene, camera);
      lastPose = pose;
    } finally {
      renderer.setRenderTarget(null);
      scene.overrideMaterial = null;
      scene.background = background;
    }
  }
  return { material, update };
}

// Short-range screen-space occlusion in millimetres. This picks out recesses
// in the dial brackets, the underside of the top plate and the roller contacts.
function makeFinish(T, renderer, scene, camera) {
  const size = new T.Vector2(),
    screen = new T.Scene(),
    lens = new T.OrthographicCamera(-1, 1, 1, -1, 0, 2);
  const gl = renderer.getContext();
  const supported = gl.getInternalformatParameter(gl.RENDERBUFFER, gl.RGBA16F, gl.SAMPLES);
  const target = new T.WebGLRenderTarget(1, 1, {
    samples: Math.min(4, supported[0] || 0),
    type: T.HalfFloatType,
    depthTexture: new T.DepthTexture(1, 1, T.UnsignedIntType),
  });
  // Keep the original colour image separate. A full-size RGBA8 buffer holds
  // linear depth in RGB and ambient visibility in alpha, one per screen pixel.
  const visibility = new T.WebGLRenderTarget(1, 1, { depthBuffer: false });
  const vertexShader = `
    varying vec2 coord;
    void main(){ coord=uv; gl_Position=vec4(position.xy,0.,1.); }`;
  const common = `
    #include <packing>
    varying vec2 coord;
    uniform vec2 size;
    uniform float far;
    float grain(vec2 co) {
      return fract(52.982 * fract(dot(co,vec2(.06711056,.00583715))));
    }`;
  const ambient = new T.ShaderMaterial({
    depthTest: false,
    depthWrite: false,
    uniforms: {
      zbuffer: { value: target.depthTexture },
      size: { value: size },
      clipToWorld: { value: new T.Matrix4() },
      near: { value: camera.near },
      far: { value: camera.far },
    },
    vertexShader,
    fragmentShader: common + `
      uniform sampler2D zbuffer;
      uniform mat4 clipToWorld;
      uniform float near;
      const float aoRange=54.;
      const int pairs=16;
      float linearDepth(float s) {
        return near*far/(far-s*(far-near));
      }
      float depth(vec2 uv) {
        return linearDepth(texture2D(zbuffer,clamp(uv,vec2(.0001),vec2(.9999))).r);
      }
      float occlusion(float z,float phase){
        float px=.4251*z/size.y;
        float occ=0.;
        // Each pair covers both directions, so a half turn spans all angles.
        float angle=phase*3.141593;
        vec2 dir=vec2(cos(angle),sin(angle));
        // Stagger the radii as well as the angles to avoid rings at high zoom.
        float shift=fract(dot(gl_FragCoord.xy,vec2(.75487767,.56984029)));
        for(int i=0;i<pairs;i++){
          float r=(float(i)+fract(shift+float(i)*.618034))/float(pairs);
          float mm=max(1.35*px,24.*r*r);
          vec2 off=dir*mm/(px*size);
          float a=z-depth(coord+off);
          float b=z-depth(coord-off);

          // Paired samples cancel on a sloping plane.
          vec2 diff=vec2(a,b);
          vec2 ang=diff*inversesqrt(diff*diff+vec2(mm*mm));
          float local=1.-smoothstep(8.,aoRange,max(abs(a),abs(b)));
          occ+=max(0.,(ang.x+ang.y)*.5-.038)*local;
          dir=mat2(-.737,.675,-.675,-.737)*dir;
        }
        // At grazing angles the clipped tabletop can look like a crease.
        // Only apply occlusion where the full depth range fits in the scene.
        return (occ/float(pairs))*smoothstep(aoRange,2.*aoRange,far-z);
      }
      void main(){
        float s=texture2D(zbuffer,coord).r;
        vec4 world=clipToWorld*vec4(coord*2.-1.,s*2.-1.,1.);
        float height=world.y/world.w;
        // The paper and table already have view-independent contact shadows.
        float z=linearDepth(s);
        if(height<=.3 || z>=far-aoRange){
          gl_FragColor=vec4(0.);
          return;
        }
        float occ=occlusion(z,grain(gl_FragCoord.xy))*smoothstep(.3,1.5,height);
        gl_FragColor=vec4(packDepthToRGB(z/far),exp(-occ*2.94));
      }`,
  });
  const finish = new T.ShaderMaterial({
    depthTest: false,
    depthWrite: false,
    uniforms: {
      picture: { value: target.texture },
      visibility: { value: visibility.texture },
      size: ambient.uniforms.size,
      far: ambient.uniforms.far,
    },
    vertexShader,
    fragmentShader: common + `
      uniform sampler2D picture,visibility;
      vec2 sampleAO(ivec2 p){
        vec4 sampleData=texelFetch(visibility,clamp(p,ivec2(0),ivec2(size)-1),0);
        return vec2(unpackRGBToDepth(sampleData.rgb)*far,sampleData.a);
      }
      float slope(float left,float right){
        return abs(left)<abs(right) ? left : right;
      }
      float filteredAO(){
        ivec2 p=ivec2(gl_FragCoord.xy);
        vec2 center=sampleAO(p);
        float z=center.x;
        if(z==0.) return 1.;
        // Use the nearest side to follow tilted plates and curved drums.
        // Reject samples that jump off that surface at an edge or a gap.
        vec2 grad=vec2(
          slope(z-sampleAO(p-ivec2(1,0)).x,sampleAO(p+ivec2(1,0)).x-z),
          slope(z-sampleAO(p-ivec2(0,1)).x,sampleAO(p+ivec2(0,1)).x-z));
        float px=.4251*z/size.y;
        grad=clamp(grad,vec2(-8.*px),vec2(8.*px));
        // Widen the 5x5 filter at close range. At overview scale even a
        // single pixel may span several of the finer mechanical features.
        float falloff=mix(.26,.8,smoothstep(.15,.75,px));
        vec2 sum=vec2(center.y,1.);
        for(int y=-2;y<=2;y++) for(int x=-2;x<=2;x++){
          if(x==0 && y==0) continue;
          ivec2 offset=ivec2(x,y);
          vec2 n=sampleAO(p+offset);
          float gap=abs(n.x-z-dot(grad,vec2(offset)))/px;
          float weight=exp2(-falloff*float(x*x+y*y))*(1.-smoothstep(.5,2.5,gap));
          sum+=weight*vec2(n.y,1.);
        }
        return sum.x/sum.y;
      }
      void main(){
        // Apply only a scalar light factor to the untouched metal and markings.
        vec3 base=texture2D(picture,coord).rgb*filteredAO();
        float phase=grain(gl_FragCoord.xy);
        float peak=max(base.r,max(base.g,base.b));
        if(peak>.72)base*=(1.-.0784/(peak-.44))/peak;
        vec2 vignette=coord-.5;
        base*=1.-.29*dot(vignette,vignette);
        gl_FragColor=vec4(base,1.);
        #include <colorspace_fragment>
        gl_FragColor.rgb+=(phase-.5)*.005;
      }`,
  });
  const quad = new T.Mesh(new T.PlaneGeometry(2, 2), ambient);
  screen.add(quad);
  return {
    draw() {
      ambient.uniforms.near.value = camera.near;
      ambient.uniforms.far.value = camera.far;
      ambient.uniforms.clipToWorld.value.multiplyMatrices(camera.matrixWorld, camera.projectionMatrixInverse);
      renderer.getDrawingBufferSize(size);
      target.setSize(size.x, size.y);
      visibility.setSize(size.x, size.y);
      renderer.setRenderTarget(target);
      renderer.render(scene, camera);
      quad.material = ambient;
      renderer.setRenderTarget(visibility);
      renderer.render(screen, lens);
      quad.material = finish;
      renderer.setRenderTarget(null);
      renderer.render(screen, lens);
    },
  };
}
