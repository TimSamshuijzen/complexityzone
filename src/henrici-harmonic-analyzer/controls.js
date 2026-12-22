(() => {
  'use strict';
  const $ = (id) => document.getElementById(id);
  const icons = {
    book: 'M12 6Q7 3 2 5v14q5-2 10 1 5-3 10-1V5q-5-2-10 1v14',
    sound: 'M3 9h4l5-4v14l-5-4H3z M16 8q4 4 0 8 M19 5q7 7 0 14',
    muted: 'M3 9h4l5-4v14l-5-4H3z M16 9l6 6m0-6-6 6',
    expand: 'M9 4H4v5m11-5h5v5M4 15v5h5m6 0h5v-5',
    exit: 'M4 9h5V4m6 0v5h5M4 15h5v5m6 0v-5h5',
    plus: 'M5 12h14M12 5v14',
    minus: 'M5 12h14',
    focus:
      'M9 3H5Q3 3 3 5v4m12-6h4q2 0 2 2v4M3 15v4q0 2 2 2h4m6 0h4q2 0 2-2v-4 M16 12a4 4 0 1 1-8 0 4 4 0 1 1 8 0',
    cube: 'M12 2l9 5v10l-9 5-9-5V7z M12 22V12L3 7m9 5 9-5',
    down: 'M6 9l6 6 6-6',
    close: 'M6 6l12 12M6 18 18 6',
    rewind: 'M3 10a9 9 0 1 1 2 8 M3 4v6h6',
    chart: 'M4 19V9m5 10V4m6 15V7m5 12v-6',
    play: 'M5 3.8q0-2 1.8-1l14 8.2q1.6 1 0 2l-14 8.2q-1.8 1-1.8-1z',
    pause: 'M5 3h5v18H5z M14 3h5v18h-5z',
    check: 'M5 12l5 5L20 6',
    orbit: 'M18 7c7 2 5 8-2 9-5 1-12 0-14-3-1-3 3-6 7-6M6 4l4 3-3 4M12 3v18',
    wheel: 'M5 9a7 7 0 0 1 14 0v6a7 7 0 0 1-14 0zM12 6v4',
    hand: 'M9 11V4a2 2 0 0 1 4 0v6-3a2 2 0 0 1 4 0v4-2a2 2 0 0 1 4 0v6q0 7-7 7h-1c-4 0-6-3-10-9q-1-3 2-2l4 4M5 11V7a2 2 0 0 1 4 0',
    pencil: 'M4 16 17 3l4 4-13 13-5 1z M14 6l4 4',
  };
  function icon(key) {
    const filled = key === 'play' || key === 'pause';
    return (
      '<svg viewBox="0 0 24 24" fill="' +
      (filled ? 'currentColor' : 'none') +
      '" stroke="currentColor" stroke-width="' +
      (filled ? 0 : 1.75) +
      '" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="' +
      icons[key] +
      '"/></svg>'
    );
  }
  function waveIcon(name) {
    if (name === 'Custom') return icon('pencil');
    const f = Analyzer.shapes[name];
    let d = '';
    for (let i = 0; i <= 100; i++)
      d += (i ? 'L' : 'M') + (1 + 0.36 * i) + ' ' + (13 - f((i / 100) * Analyzer.TAU) * 0.115);
    return (
      '<svg viewBox="0 0 38 26" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round" aria-hidden="true"><path d="' +
      d +
      '"/></svg>'
    );
  }
  document.querySelectorAll('[data-icon]').forEach((e) => (e.innerHTML = icon(e.dataset.icon)));
  let studio;
  try {
    studio = makeStudio(THREE, $('scene'));
  } catch (error) {
    $('loading').textContent = 'The 3D view could not start. Enable WebGL 2 and reload the page.';
    console.error(error);
    return;
  }
  const audio = makeSound(),
    { span, settings } = Analyzer;
  const canvas = $('scene'),
    seek = $('seek'),
    menu = $('menu');
  const orders = (idx) => [...settings[idx]].sort((a, b) => a - b);
  const clamp = (x) => Math.max(0, Math.min(1, x));
  let wave = 'Composite',
    bank = 0,
    speed = 1,
    running = false;
  let data = Analyzer.prepare(wave),
    progress = data.atX(0.18),
    point = data.sample(progress);
  let frame = 0,
    lastTime = 0,
    lastMove = 0,
    noticeTimer,
    owner;
  let saved = new Map(),
    drawing = new Float64Array(257);
  function paint() {
    studio.draw(data, [...saved.values()], $('overlay').checked);
    request();
  }
  function request() {
    if (!frame) frame = requestAnimationFrame(animate);
  }
  function animate(now) {
    frame = 0;
    if (running) {
      // Discard sleep time when a tab becomes inactive.
      const dt = Math.max(0, Math.min(0.24, (now - lastTime) / 1000));
      setPosition(progress + (dt * speed) / 15, false, dt);
    }
    lastTime = now;
    const moving = studio.render(now, point, bank, data.curve[0].y);
    if (moving || running) request();
    $('loading').hidden = true;
  }
  function notify(message) {
    clearTimeout(noticeTimer);
    $('notice').textContent = message;
    $('notice').hidden = false;
    noticeTimer = setTimeout(() => ($('notice').hidden = true), 2400);
  }
  function setPosition(t, silent = false, frameTime) {
    const prev = point;
    progress = clamp(t);
    point = data.sample(progress);
    if (!silent && (prev.u !== point.u || prev.y !== point.y)) {
      // Use the time that actually advanced the model during playback.
      // Ignore the initial jump when clicking a new point on the curve.
      const now = performance.now();
      const dt = frameTime ?? (now - lastMove) / 1000;
      if (running || (lastMove && dt < 0.2)) {
        audio.roll((point.u - prev.u) * span, point.y - prev.y, dt, point.u, running);
      }
      lastMove = now;
    }
    if (progress === 1 && (prev.u !== 1 || prev.y !== point.y || running)) {
      if (running) play(false);
      else audio.stop();
      if (!silent) {
        for (const n of settings[bank]) saved.set(n, point.measure(n));
        $('overlay').disabled = $('clear').disabled = false;
        if ($('overlay').checked) paint();
        if ($('readout').hidden) notify('Pass complete · Three harmonics saved');
        audio.tap(0.34, 0.85);
      }
    }
    seek.value = Math.round(progress * 10000);
    seek.style.setProperty('--progress', progress * 100 + '%');
    const deg = (progress < 1 ? Math.round(point.u * 360) : 360) + '°';
    $('angle').textContent = deg;
    seek.setAttribute('aria-valuetext', deg);
    showResults();
    request();
  }
  function play(start = !running) {
    if (start && progress === 1) setPosition(0, true);
    running = start;
    lastMove = 0;
    $('play').querySelector('span').innerHTML = icon(running ? 'pause' : 'play');
    $('play').querySelector('b').textContent = running ? 'Pause' : 'Trace';
    if (start) {
      audio.enable();
      audio.tap(0.32, 0.85);
      lastTime = performance.now();
      request();
    } else {
      audio.stop();
      if (progress < 1) audio.tap(0.25, 0.8);
    }
  }
  function rewind() {
    if (running) play(false);
    else audio.stop();
    lastMove = 0;
    audio.enable();
    audio.tap(0.52, 0.76);
    audio.tap(0.42, 1.25, 0.056);
    $('notice').hidden = true;
    setPosition(0, true);
  }
  function clearResults() {
    saved.clear();
    $('clear').disabled = $('overlay').disabled = true;
    $('overlay').checked = false;
    showResults();
    paint();
  }
  function chooseWave(name) {
    wave = name;
    data = Analyzer.prepare(wave, drawing);
    $('waveName').textContent = name;
    $('waveIcon').innerHTML = waveIcon(name);
    rewind();
    clearResults();
  }
  function changeBank(idx) {
    bank = idx;
    $('orderName').textContent = orders(idx).join(', ');
    rewind();
    audio.tap(0.32, 1.34, 0.12);
  }
  const format = (x) => (Math.abs(x) < 0.005 ? 0 : x).toFixed(2).replace('-', '−');
  function showResults() {
    if ($('readout').hidden) return;
    $('state').textContent =
      progress === 1 ? 'Final coefficients' : progress === 0 ? 'At zero' : 'Partial readings';
    const rows = orders(bank).map((n) => point.measure(n));
    $('results').innerHTML = rows
      .map(
        ({ n, a, b }) =>
          '<tr><td>' +
          n +
          '</td><td>' +
          format(a) +
          '</td><td>' +
          format(b) +
          '</td><td>' +
          format(Math.hypot(a, b)) +
          '</td></tr>'
      )
      .join('');
    const c = $('spectrum').getContext('2d');
    c.clearRect(0, 0, 640, 196);
    c.textAlign = 'center';
    c.font = '22px Consolas, monospace';
    const amp = (o) => Math.hypot(o.a, o.b);
    const max = Math.max(50, ...rows.map(amp), ...[...saved.values()].map(amp));
    for (let n = 1; n <= 18; n++) {
      const left = (n - 1) * 35 + 12,
        obj = rows.find((row) => row.n === n);
      c.fillStyle = '#e7e5df';
      c.fillRect(left, 8, 22, 145);
      if (saved.has(n)) {
        c.fillStyle = '#2d827a';
        c.fillRect(left, 153, 22, (-145 * amp(saved.get(n))) / max);
      }
      if (obj && progress < 1) {
        c.fillStyle = '#ca4426';
        c.fillRect(left + 3, 153, 16, (-145 * amp(obj)) / max);
      }
      c.fillStyle = obj ? '#272625' : '#757672';
      c.fillText(n, left + 11, 185);
    }
    $('measured').textContent = saved.size
      ? 'Saved orders ' +
        [...saved.keys()].sort((a, b) => a - b).join(', ') +
        '. Green bars show completed measurements.'
      : 'Complete a trace to save its coefficients.';
  }
  $('readings').onclick = () => {
    $('readout').hidden = !$('readout').hidden;
    $('readings').setAttribute('aria-expanded', !$('readout').hidden);
    studio.resize();
    showResults();
    request();
  };
  $('clear').onclick = clearResults;
  $('overlay').onchange = paint;
  $('play').onclick = () => play();
  $('reset').onclick = rewind;
  seek.onpointerdown = () => (lastMove = 0);
  seek.onchange = () => {
    if (!running) audio.stop();
  };
  seek.oninput = () => {
    if (running) play(false);
    audio.enable();
    setPosition(+seek.value / 10000);
  };
  $('sound').onclick = () => {
    const on = audio.toggle();
    $('sound').innerHTML = icon(on ? 'sound' : 'muted');
    $('sound').setAttribute('aria-pressed', on);
    $('sound').title = (on ? 'Mute' : 'Enable') + ' sound (M)';
  };
  $('full').hidden = !document.fullscreenEnabled;
  $('full').onclick = async () => {
    try {
      if (document.fullscreenElement) await document.exitFullscreen();
      else await document.documentElement.requestFullscreen();
    } catch {
      notify('Fullscreen unavailable');
    }
  };
  document.onfullscreenchange = () => {
    const full = !!document.fullscreenElement;
    $('full').innerHTML = icon(full ? 'exit' : 'expand');
    $('full').title = (full ? 'Exit' : 'Enter') + ' fullscreen (F)';
    $('full').setAttribute('aria-label', $('full').title);
  };
  function showView(name) {
    studio.setView(name);
    request();
  }
  $('plus').onclick = () => {
    studio.dolly(0.79);
    request();
  };
  $('minus').onclick = () => {
    studio.dolly(1 / 0.79);
    request();
  };
  const resetView = () => showView(studio.defaultView);
  $('home').onclick = resetView;
  $('guideBtn').onclick = () => {
    if (running) play(false);
    $('guide').showModal();
  };
  // The guide uses the same integrals as the instrument, with its own tracer.
  function setupSquareExample() {
    const square = Analyzer.prepare('Square');
    const slider = $('squareSeek');
    function update() {
      const progress = slider.valueAsNumber / slider.max;
      const p = square.sample(progress);
      const angle = 360 * p.u;
      $('squareTip').setAttribute('cx', angle);
      $('squareTip').setAttribute('cy', -p.y / 2);
      $('squareFirst').value = format(p.measure(1).b) + ' mm';
      $('squareSecond').value = format(p.measure(2).b) + ' mm';
      slider.style.setProperty('--progress', progress * 100 + '%');
      slider.setAttribute('aria-valuetext', Math.round(angle) + '°, height ' + Math.round(p.y) + ' mm');
    }
    slider.oninput = update;
    update();
  }
  $('guideBtn').addEventListener('click', setupSquareExample, { once: true });
  document.querySelectorAll('[data-view]').forEach(
    (el) =>
      (el.onclick = () => {
        $('guide').close();
        showView(el.dataset.view);
      })
  );
  document.querySelectorAll('[data-close]').forEach(
    (el) =>
      (el.onclick = () => {
        if (el.dataset.close === 'readout') $('readings').click();
        else $(el.dataset.close).close();
      })
  );
  document.querySelectorAll('dialog').forEach((el) =>
    el.addEventListener('click', (e) => {
      if (e.target !== el) return;
      const r = el.getBoundingClientRect();
      if (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom) el.close();
    })
  );
  function closeMenu() {
    menu.hidden = true;
    if (owner) owner.setAttribute('aria-expanded', 'false');
    owner = null;
  }
  function choices(id, title, items, selected, change) {
    const btn = $(id);
    btn.onclick = () => {
      const again = btn === owner;
      closeMenu();
      if (again) return;
      owner = btn;
      btn.setAttribute('aria-expanded', 'true');
      menu.innerHTML = '<small>' + title + '</small>';
      items.forEach((item, i) => {
        const el = document.createElement('button');
        const active = selected() === i;
        el.innerHTML = item + (active ? '<span data-icon="check">' + icon('check') + '</span>' : '');
        el.setAttribute('aria-current', active);
        el.onclick = () => {
          closeMenu();
          btn.focus({ preventScroll: true });
          change(i);
        };
        menu.append(el);
      });
      const rect = btn.getBoundingClientRect();
      menu.hidden = false;
      const w = menu.offsetWidth,
        h = menu.offsetHeight;
      let left = rect.left + rect.width / 2 - w / 2,
        top = rect.top - h - 22;
      if (id === 'views' && rect.right > innerWidth * 0.7) {
        left = rect.left - w - 16;
        top = rect.top - 10;
      }
      menu.style.left = Math.max(8, Math.min(innerWidth - w - 8, left)) + 'px';
      menu.style.top = Math.max(8, Math.min(innerHeight - h - 8, top)) + 'px';
      (menu.querySelector('[aria-current=true]') || menu.querySelector('button')).focus({
        preventScroll: true,
      });
    };
  }
  document.addEventListener('pointerdown', (e) => {
    if (!menu.contains(e.target) && !owner?.contains(e.target)) closeMenu();
  });
  menu.onkeydown = (e) => {
    if (!['ArrowDown', 'ArrowUp'].includes(e.key)) return;
    e.preventDefault();
    const buttons = [...menu.querySelectorAll('button')],
      i = buttons.indexOf(document.activeElement);
    buttons[(i + (e.key === 'ArrowDown' ? 1 : -1) + buttons.length) % buttons.length].focus();
  };
  const presets = [...Object.keys(Analyzer.shapes), 'Custom'];
  choices(
    'wave',
    'Waveform',
    presets.map(
      (n) => '<span class="wave">' + waveIcon(n) + '</span>' + (n === 'Custom' ? 'Draw your own…' : n)
    ),
    () => presets.indexOf(wave),
    (i) => (i === presets.length - 1 ? openPad() : chooseWave(presets[i]))
  );
  choices(
    'orders',
    'Pulley settings',
    settings.map((_, i) => orders(i).join(', ')),
    () => bank,
    changeBank
  );
  choices(
    'views',
    'Camera views',
    studio.views,
    () => studio.views.indexOf(studio.view),
    (i) => showView(studio.views[i])
  );
  const speeds = [0.25, 0.5, 1, 1.5, 2, 4];
  choices(
    'speed',
    'Tracing speed',
    speeds.map((s) => s + '×'),
    () => speeds.indexOf(speed),
    (i) => {
      speed = speeds[i];
      $('speed').querySelector('b').textContent = speed + '×';
    }
  );
  window.addEventListener('resize', () => {
    closeMenu();
    studio.resize();
    request();
  });
  document.addEventListener('visibilitychange', () => {
    if (document.hidden && running) play(false);
  });
  document.addEventListener('keydown', (e) => {
    if (e.ctrlKey || e.altKey || e.metaKey || document.querySelector('dialog[open]')) return;
    if (e.key === 'Escape') {
      if (owner) {
        owner.focus();
        closeMenu();
      } else if (!$('readout').hidden) $('readings').click();
      return;
    }
    if (e.key === ' ' && e.target.matches('button:focus-visible, input[type=checkbox]')) return;
    if (e.key === ' ') {
      e.preventDefault();
      if (!e.repeat) play();
      return;
    }
    const id = {
      r: 'reset',
      m: 'sound',
      v: 'views',
      h: 'home',
      f: 'full',
      '+': 'plus',
      '=': 'plus',
      '-': 'minus',
    }[e.key.toLowerCase()];
    if (id && !$(id).hidden) $(id).click();
  });

  // Pick the tracing head independently of its handle height. Integrate
  // incremental horizontal drag in the paper plane, so grabbing a knob
  // never jumps the pointer to a different position on the drawing.
  const fingers = new Map();
  let action = '',
    anchor,
    traceU;
  const xy = (e) => ({ x: e.clientX, y: e.clientY });
  function pinch() {
    const [a, b] = [...fingers.values()];
    return { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2, d: Math.max(1, Math.hypot(a.x - b.x, a.y - b.y)) };
  }
  canvas.oncontextmenu = (e) => e.preventDefault();
  canvas.onpointerdown = (e) => {
    canvas.setPointerCapture(e.pointerId);
    const p = xy(e);
    fingers.set(e.pointerId, p);
    if (fingers.size > 1) {
      action = 'pinch';
      anchor = pinch();
      return;
    }
    anchor = p;
    if (e.button === 2 || e.shiftKey || e.button === 1) action = 'move';
    else if (studio.hitTracer(p.x, p.y)) {
      action = 'trace';
      traceU = point.u;
      if (running) play(false);
      audio.enable();
      audio.tap(0.25);
      lastMove = performance.now();
    } else {
      const at = studio.hitCurve(p.x, p.y, data, e.pointerType === 'touch' ? 18 : 10);
      if (at == null) action = 'orbit';
      else {
        if (running) play(false);
        audio.enable();
        audio.tap(0.23);
        lastMove = 0;
        setPosition(at);
        action = 'curve';
        traceU = point.u;
      }
    }
  };
  canvas.onpointermove = (e) => {
    const p = xy(e);
    if (!fingers.has(e.pointerId)) {
      if (e.pointerType === 'mouse')
        canvas.style.cursor = studio.hitTracer(p.x, p.y)
          ? 'ew-resize'
          : studio.hitCurve(p.x, p.y, data, 10) != null
            ? 'pointer'
            : 'grab';
      return;
    }
    fingers.set(e.pointerId, p);
    if (action === 'pinch') {
      const cur = pinch();
      studio.dolly(anchor.d / cur.d);
      studio.move(cur.x - anchor.x, cur.y - anchor.y);
      anchor = cur;
      request();
      return;
    }
    const dx = p.x - anchor.x,
      dy = p.y - anchor.y;
    if (action === 'orbit') studio.orbit(dx, dy);
    if (action === 'move') studio.move(dx, dy);
    if (action === 'trace' || action === 'curve') {
      const hit = action === 'curve' ? studio.hitCurve(p.x, p.y, data, 22) : null;
      if (hit != null) {
        setPosition(hit);
        traceU = point.u;
      } else {
        const a = studio.surface(anchor.x, anchor.y),
          b = studio.surface(p.x, p.y);
        const delta = a && b && Math.abs(b.x - a.x) < 45 ? (b.x - a.x) / span : dx / innerWidth;
        traceU = clamp(traceU + delta);
        setPosition(data.atX(traceU));
      }
    }
    anchor = p;
    request();
  };
  canvas.onpointercancel =
    canvas.onlostpointercapture =
    canvas.onpointerup =
      (e) => {
        if (!fingers.delete(e.pointerId)) return;
        if (action === 'trace' || action === 'curve') audio.stop();
        if (fingers.size === 1) {
          action = 'orbit';
          anchor = [...fingers.values()][0];
        } else if (!fingers.size) action = '';
      };
  canvas.ondblclick = resetView;
  canvas.onwheel = (e) => {
    e.preventDefault();
    studio.dolly(Math.exp(Math.max(-0.35, Math.min(0.35, e.deltaY * (e.deltaMode === 1 ? 0.035 : 0.00135)))));
    request();
  };
  let pen = null,
    work;
  const pad = $('pad');
  function openPad() {
    if (running) play(false);
    work = drawing.slice();
    drawPad();
    $('sketch').showModal();
  }
  function drawPad() {
    const c = pad.getContext('2d');
    c.fillStyle = '#fffcf5';
    c.fillRect(0, 0, 1000, 450);
    for (let i = 0; i < 1000; i += 50) {
      c.fillStyle = '#deded7';
      c.fillRect(i, 0, 1.3, 450);
      if (i < 450) c.fillRect(0, i + 25, 1000, 1.3);
    }
    c.fillStyle = '#8c8f89';
    c.fillRect(0, 224, 1000, 2);
    c.beginPath();
    work.forEach((v, i) => c.lineTo((i / 256) * 1000, 225 - v * 2.35));
    c.lineWidth = 4;
    c.strokeStyle = '#c84224';
    c.lineJoin = 'round';
    c.stroke();
  }
  function drawAt(e) {
    const r = pad.getBoundingClientRect();
    const i = Math.round(clamp((e.clientX - r.left) / r.width) * 256);
    const y = 188 * (0.5 - clamp((e.clientY - r.top) / r.height));
    if (pen && pen.i !== i) {
      for (let j = Math.min(i, pen.i); j <= Math.max(i, pen.i); j++)
        work[j] = pen.y + ((j - pen.i) / (i - pen.i)) * (y - pen.y);
    }
    work[i] = y;
    if (!i || i === 256) work[0] = work[256] = y;
    pen = { i, y };
    drawPad();
  }
  pad.onpointerdown = (e) => {
    pad.setPointerCapture(e.pointerId);
    drawAt(e);
  };
  pad.onpointermove = (e) => {
    if (pen) drawAt(e);
  };
  pad.onpointercancel = pad.onpointerup = pad.onlostpointercapture = () => (pen = null);
  $('erase').onclick = () => {
    work.fill(0);
    drawPad();
  };
  $('apply').onclick = () => {
    drawing = work.slice();
    $('sketch').close();
    chooseWave('Custom');
  };
  $('waveIcon').innerHTML = waveIcon(wave);
  paint();
  setPosition(progress, true);
})();
