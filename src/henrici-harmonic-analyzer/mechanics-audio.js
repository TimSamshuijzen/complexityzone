// A rolling axle, a dry stylus scraping paper and short, damped metal
// impacts. No motor or metronome: motion is driven entirely by the user.
function makeSound() {
  let ctx,
    master,
    buffer,
    pan,
    enabled = true,
    layers = [],
    travel = 0,
    threshold = 5,
    sign = 0;
  let roller, body;
  const level = 1.12;
  function enable() {
    if (!enabled || !window.AudioContext) return;
    if (ctx) {
      if (ctx.state === 'suspended') ctx.resume();
      return;
    }
    ctx = new AudioContext();
    master = ctx.createGain();
    master.gain.value = level;
    pan = ctx.createStereoPanner();
    pan.connect(master);
    master.connect(ctx.destination);
    buffer = ctx.createBuffer(1, ctx.sampleRate * 3, ctx.sampleRate);
    const data = buffer.getChannelData(0);
    let bump = 0;
    for (let i = 0; i < data.length; i++) {
      if (i % 570 === 0) bump = Math.random() ** 2;
      data[i] = (Math.random() * 2 - 1) * (0.42 + 0.58 * bump);
    }
    for (const [freq, q] of [
      [173, 4.6],
      [487, 4.3],
      [2180, 1.17],
      [4840, 1.97],
    ]) {
      const noise = ctx.createBufferSource(),
        filter = ctx.createBiquadFilter(),
        gain = ctx.createGain();
      noise.buffer = buffer;
      noise.loop = true;
      filter.type = 'bandpass';
      filter.frequency.value = freq;
      filter.Q.value = q;
      gain.gain.value = 0;
      noise.connect(filter).connect(gain).connect(pan);
      noise.start(0, Math.random() * 2);
      layers.push({ noise, filter, gain: gain.gain, freq });
    }
    // A very quiet pitched resonance, excited by the surface of the shaft.
    roller = ctx.createOscillator();
    roller.type = 'triangle';
    body = ctx.createGain();
    body.gain.value = 0;
    roller.connect(body).connect(pan);
    roller.start();
  }
  function tap(volume = 0.65, pitch = 1, delay = 0) {
    if (!ctx || !enabled) return;
    const t = ctx.currentTime + delay,
      detune = pitch * (0.935 + 0.13 * Math.random());
    const contact = ctx.createBufferSource(),
      envelope = ctx.createGain(),
      low = ctx.createBiquadFilter();
    low.frequency.value = 3100 * detune;
    contact.buffer = buffer;
    envelope.gain.setValueAtTime(volume * 0.49, t);
    envelope.gain.exponentialRampToValueAtTime(0.00001, t + 0.039);
    contact.connect(low).connect(envelope).connect(master);
    contact.start(t, Math.random());
    contact.stop(t + 0.04);
    for (const [f, v, d] of [
      [292, 0.12, 0.099],
      [647, 0.091, 0.106],
      [1540, 0.061, 0.084],
      [2913, 0.031, 0.062],
      [4972, 0.017, 0.041],
    ]) {
      const ring = ctx.createOscillator(),
        gain = ctx.createGain();
      ring.frequency.value = f * detune;
      gain.gain.setValueAtTime(0.00001, t);
      gain.gain.exponentialRampToValueAtTime(v * volume, t + 0.0015);
      gain.gain.exponentialRampToValueAtTime(0.00001, t + d);
      ring.connect(gain).connect(pan);
      ring.start(t);
      ring.stop(t + d);
    }
  }
  function roll(dx, dy, dt, x) {
    if (!ctx || !enabled) return;
    const v = Math.min(2, Math.hypot(dx, dy) / Math.max(0.01, dt) / 45),
      y = Math.min(1.7, Math.abs(dy) / Math.max(0.01, dt) / 45);
    const t = ctx.currentTime;
    pan.pan.setTargetAtTime((x - 0.5) * 0.84, t, 0.04);
    roller.frequency.setTargetAtTime(82 + 52 * y + 8 * v, t, 0.06);
    body.gain.cancelScheduledValues(t);
    body.gain.setTargetAtTime(0.006 * y, t, 0.027);
    body.gain.setTargetAtTime(0, t + 0.075, 0.065);
    if (Math.abs(dy) > 0.045) {
      if (sign && sign !== Math.sign(dy)) {
        tap(0.14, 0.72);
        tap(0.075, 1.05, 0.029);
      }
      sign = Math.sign(dy);
    }
    layers.forEach(({ noise, filter, gain, freq }, i) => {
      noise.playbackRate.setTargetAtTime(0.63 + 0.27 * v + 0.07 * i, t, 0.06);
      filter.frequency.setTargetAtTime(freq * (0.83 + 0.18 * (i === 0 ? y : v)), t, 0.05);
      gain.cancelScheduledValues(t);
      gain.setTargetAtTime([0.76 * y + 0.28 * v, 0.29 * v, 0.031 * v, 0.015 * v][i], t, 0.022);
      gain.setTargetAtTime(0, t + 0.085, 0.045);
    });
    travel += Math.abs(dy) + 0.33 * Math.abs(dx);
    if (travel >= threshold) {
      const strength = 0.064 + 0.096 * Math.random();
      tap(strength, 0.72 + 0.58 * Math.random());
      if (Math.random() < 0.36) tap(strength * 0.52, 1.3, 0.018 + Math.random() * 0.032);
      travel = 0;
      threshold = 2.3 + Math.random() * 5;
    }
  }
  function toggle() {
    enabled = !enabled;
    if (enabled) enable();
    if (ctx) master.gain.setTargetAtTime(enabled ? level : 0, ctx.currentTime, 0.01);
    if (enabled) tap(0.6);
    return enabled;
  }
  return { enable, tap, roll, toggle };
}
