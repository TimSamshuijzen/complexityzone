// Build a seamless rolling sound once. The shaft gives it a low pitch,
// with quieter resonances around that pitch from the wheel and frame.
function makeRollingBuffer(ctx) {
  const seconds = 6,
    rate = 12000;
  const buffer = ctx.createBuffer(1, seconds * rate, rate);
  const samples = buffer.getChannelData(0);
  const turn = (Math.PI * 2) / samples.length;
  // Fixed variations keep the same instrument timbre on every visit.
  let seed = 34;
  function fraction() {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed / 4294967296;
  }

  function addPartial(hz, weight) {
    // Whole cycles meet without a click. A sine recurrence keeps startup cheap.
    const step = turn * Math.round(hz * seconds);
    const phase = fraction() * 2 * Math.PI;
    const coefficient = 2 * Math.cos(step);
    let previous = weight * Math.sin(phase - step);
    let current = weight * Math.sin(phase);
    for (let i = 0; i < samples.length; i++) {
      samples[i] += current;
      const next = coefficient * current - previous;
      previous = current;
      current = next;
    }
  }

  // Closely spaced frequencies give the contact a little texture without
  // a steady whistle. Most of the energy stays in the first two bands.
  for (const [center, width, gain, count] of [
    [59, 15, 0.23, 18],
    [95, 20, 0.245, 20],
    [139, 24, 0.145, 21],
    [196, 38, 0.172, 23],
    [281, 51, 0.127, 24],
    [371, 29, 0.079, 25],
    [509, 80, 0.063, 26],
    [716, 76, 0.034, 28],
  ]) {
    for (let k = 0; k < count; k++) {
      const hz = center + width * (((k + fraction()) * 2) / count - 1);
      addPartial(hz, gain / Math.sqrt(count));
    }
  }
  for (let i = 0; i < samples.length; i++) {
    const t = i * turn;
    const phase = 96 * seconds * t + 2.1 * Math.sin(7 * t) + 0.87 * Math.sin(23 * t) + 0.38 * Math.sin(49 * t);
    const body = 0.39 * Math.sin(phase) + 0.15 * Math.sin(2 * phase + 0.6) + 0.076 * Math.sin(3 * phase + 1);
    samples[i] = 0.87 * Math.tanh(1.3 * (samples[i] + body));
  }
  return buffer;
}

function makeSound() {
  let ctx, master, pan, wheel, volume;
  let enabled = true,
    lastRoll = -1;

  function enable() {
    if (!enabled || !window.AudioContext) return;
    if (ctx) {
      if (ctx.state === 'suspended') ctx.resume();
      return;
    }
    ctx = new AudioContext();
    master = ctx.createGain();
    pan = ctx.createStereoPanner();
    pan.connect(master).connect(ctx.destination);

    volume = ctx.createGain();
    volume.gain.value = 0;
    wheel = ctx.createBufferSource();
    wheel.buffer = makeRollingBuffer(ctx);
    wheel.loop = true;
    const low = ctx.createBiquadFilter();
    low.type = 'lowpass';
    low.frequency.value = 670;
    low.Q.value = -3;
    wheel.connect(low).connect(volume).connect(pan);
    wheel.start();
  }

  // Damped metal contacts are reserved for handling and operating the controls.
  function tap(strength = 0.65, pitch = 1, delay = 0) {
    if (!ctx || !enabled) return;
    const t = ctx.currentTime + delay;
    for (const [hz, gain, decay] of [
      [151, 0.13, 0.115],
      [306, 0.105, 0.098],
      [687, 0.064, 0.089],
      [1410, 0.038, 0.06],
      [2640, 0.015, 0.045],
    ]) {
      const ring = ctx.createOscillator(),
        envelope = ctx.createGain();
      ring.frequency.value = hz * pitch;
      envelope.gain.setValueAtTime(0, t);
      envelope.gain.linearRampToValueAtTime(strength * gain, t + 0.002);
      envelope.gain.exponentialRampToValueAtTime(0.00001, t + decay);
      ring.connect(envelope).connect(pan);
      ring.start(t);
      ring.stop(t + decay);
    }
  }

  function roll(dx, dy, dt, x, automatic) {
    if (!ctx || !enabled || dt <= 0) return;
    // Scale carriage travel by the wheel radii so that the sound follows
    // angular speed on both axes. The frame carries the greater load.
    const travel = Math.hypot(dx * (12.38 / 15.9), dy);
    if (!travel) return;
    const speed = travel / dt;
    const t = ctx.currentTime;
    // Glide through reversals. Limit the pitch of rapid hand movements.
    const pitch = 0.32 + (2.6 * speed) / (speed + 111);
    if (t - lastRoll > 0.35) wheel.playbackRate.setValueAtTime(pitch, t);
    else wheel.playbackRate.setTargetAtTime(pitch, t, 0.085);
    lastRoll = t;
    pan.pan.setTargetAtTime((x - 0.5) * 0.64, t, 0.06);
    const load = 1 + (0.22 * Math.abs(dy)) / travel;
    const level = 0.112 * Math.sqrt(speed / (speed + 20)) * load;
    volume.gain.cancelScheduledValues(t);
    volume.gain.setTargetAtTime(level, t, 0.042);
    // A stationary pointer sends no more events. Let the sound die away
    // even while the user is still holding the tracing head.
    if (!automatic) volume.gain.setTargetAtTime(0, t + 0.068, 0.043);
  }

  function stop() {
    if (!ctx) return;
    const t = ctx.currentTime;
    volume.gain.cancelScheduledValues(t);
    volume.gain.setTargetAtTime(0, t, 0.038);
  }

  function toggle() {
    enabled = !enabled;
    if (enabled) enable();
    else stop();
    if (ctx) master.gain.setTargetAtTime(enabled ? 1 : 0, ctx.currentTime, 0.01);
    if (enabled) tap(0.6);
    return enabled;
  }
  return { enable, tap, roll, stop, toggle };
}
