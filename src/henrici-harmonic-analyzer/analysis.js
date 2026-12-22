// One turn of the large pulley corresponds to one period on the drawing.
// Dimensions are in mm. The three columns correspond to the physical spindles.
const Analyzer = (() => {
  const TAU = Math.PI * 2,
    span = 420,
    steps = 4096;
  const settings = [
    [2, 1, 3],
    [5, 4, 6],
    [8, 7, 9],
    [4, 2, 6],
    [10, 8, 12],
    [13, 11, 15],
    [16, 14, 18],
  ];
  const shapes = {
    Composite: (t) => 42 * Math.sin(t) + 32 * Math.sin(2 * t) + 23 * Math.sin(3 * t) + 17 * Math.sin(4 * t),
    Sine: (t) => 80 * Math.sin(t),
    Cosine: (t) => 80 * Math.cos(t),
    Triangle: (t) => (160 / Math.PI) * Math.asin(Math.sin(t)),
    Square: (t) => (t < Math.PI ? 70 : -70),
    Sawtooth: (t) => 150 * (t / TAU - 0.5),
  };

  function prepare(name, sketch) {
    const curve = [],
      jumps = [],
      columns = new Uint16Array(steps + 1);
    const f =
      name === 'Custom'
        ? (u) => {
            const i = (u / TAU) * (sketch.length - 1),
              j = Math.min(Math.floor(i), sketch.length - 2);
            return sketch[j] + (i - j) * (sketch[j + 1] - sketch[j]);
          }
        : shapes[name];
    // Vertical lines are genuine strokes. Reserve part of the playback time
    // for them so that the ball rolls while the cage stands still.
    if (name === 'Square') {
      jumps.push([steps / 2, 70, -70], [steps, -70, 70]);
    } else if (name === 'Sawtooth') jumps.push([steps, 75, -75]);
    let distance = 0,
      mean = 0;
    function put(i, y) {
      const prev = curve.at(-1),
        u = i / steps;
      if (prev) {
        const du = u - prev.u;
        distance += Math.hypot(span * du, (y - prev.y) * 0.68);
        mean += (du * (y + prev.y)) / 2;
      }
      curve.push({ u, y, distance });
    }
    for (let i = 0; i <= steps; i++) {
      const jump = jumps.find((j) => j[0] === i);
      if (jump) {
        for (let j = 0; j <= 256; j++) put(i, jump[1] + ((jump[2] - jump[1]) * j) / 256);
      } else put(i, f((i / steps) * TAU));
      columns[i] = curve.length - 1;
    }
    const harmonics = [];
    // Prefix sums of the two registering wheels. Rewinding traverses the
    // same contacts in reverse and is independent of animation frame rate.
    for (let n = 1; n <= 18; n++) {
      const a = new Float64Array(curve.length),
        b = a.slice();
      for (let i = 1; i < curve.length; i++) {
        const p = curve[i - 1],
          q = curve[i],
          angle = n * Math.PI * (p.u + q.u);
        const d = n * Math.PI * (q.u - p.u);
        const delta = ((q.y - p.y) * (d ? Math.sin(d) / d : 1)) / (n * Math.PI);
        a[i] = a[i - 1] - delta * Math.sin(angle);
        b[i] = b[i - 1] + delta * Math.cos(angle);
      }
      harmonics[n] = { a, b };
    }
    function sample(progress) {
      const s = progress * distance;
      let l = 0,
        r = curve.length - 1;
      while (r - l > 1) {
        const m = (l + r) >> 1;
        if (curve[m].distance <= s) l = m;
        else r = m;
      }
      const p = curve[l],
        q = curve[r],
        k = (s - p.distance) / (q.distance - p.distance);
      const mix = (a, b) => a + (b - a) * k;
      return {
        index: l,
        fraction: k,
        curve,
        u: mix(p.u, q.u),
        y: mix(p.y, q.y),
        measure(n) {
          const { a, b } = harmonics[n];
          return { n, a: mix(a[l], a[r]), b: mix(b[l], b[r]) };
        },
      };
    }
    function atX(u, y) {
      const i = Math.round(Math.max(0, Math.min(1, u)) * steps);
      const end = columns[i];
      if (y != null) {
        const jump = jumps.find((j) => j[0] === i);
        if (jump) {
          const t = Math.max(0, Math.min(1, (y - jump[1]) / (jump[2] - jump[1])));
          return (curve[end - 256].distance + t * (curve[end].distance - curve[end - 256].distance)) / distance;
        }
      }
      return curve[end].distance / distance;
    }
    return { curve, sample, atX, mean, distance };
  }
  return { TAU, span, settings, prepare, shapes };
})();
