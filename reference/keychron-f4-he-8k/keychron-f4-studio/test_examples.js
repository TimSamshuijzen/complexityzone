// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// test_examples.js - takes f4.h, the library and the examples out of the page (src/f4studio/index.html), compiles them
// with the compiler of the page, for the simulator and for the chip of the F4, and tries most of the examples.
//
//   node test_examples.js
'use strict';
const fs = require('fs');
const os = require('os');
const path = require('path');
const zlib = require('zlib');

const SITE = path.join(__dirname, '../../../src/f4studio');
const page = fs.readFileSync(`${SITE}/index.html`, 'utf8').replace(/\r\n/g, '\n');
const blocks = [...page.matchAll(/<script type="text\/plain"(?: id="([^"]+)")?( data-\w+)?>\n([\s\S]*?)<\/script>/g)]
  .map(([, id, kind, text]) => ({ id, kind: kind?.trim(), text }));
const block = (id) => blocks.find((one) => one.id === id).text;
const examples = blocks.filter((one) => one.kind === 'data-example').map(({ text }) => ({ name: /^\/\/ (.*)/.exec(text)[1], text }));

// The compiler worker of the page, with only its messages and its load of the compiler replaced.
const folder = fs.mkdtempSync(path.join(os.tmpdir(), 'f4studio-'));
fs.copyFileSync(`${SITE}/compiler/llvm.js`, `${folder}/llvm.js`);
const createLLVM = require(`${folder}/llvm.js`);
const llvm = new WebAssembly.Module(zlib.gunzipSync(fs.readFileSync(`${SITE}/compiler/llvm.wasm.gz`)));
const CHIP = "['--target=thumbv7em-none-eabihf', '-mcpu=cortex-m4', '-mfloat-abi=hard', '-mfpu=fpv4-sp-d16'";
function compilerFor(chip) {
  const worker = block('compiler-worker.js').replace("['--target=wasm32'", chip ? CHIP : "['--target=wasm32'");
  return new Function('createLLVM', 'given', 'postMessage', `let onmessage; ${worker}
    llvm = given.llvm; headers = given.headers;
    return { compile, build, setLibrary(made) { library = made; } };`)(createLLVM, { llvm, headers }, () => {});
}
const headers = Object.fromEntries(blocks.filter((one) => one.kind === 'data-header').map(({ id, text }) => [`/f4/${id}`, text]));

let failures = 0;
function check(name, got, want) {
  const good = JSON.stringify(got) === JSON.stringify(want);
  if (!good) failures++;
  console.log(`${good ? 'ok    ' : 'FAILED'} ${name}${good ? '' : `: ${JSON.stringify(got)}, not ${JSON.stringify(want)}`}`);
}

// Runs a program, as the simulator worker does, and keeps the reports to the computer.
class F4 {
  constructor(made) {
    this.sent = [];
    this.lights = [];
    this.travel = [0, 0, 0, 0];
    const bytes = (at, length) => new Uint8Array(this.program.memory.buffer, at, length);
    this.program = new WebAssembly.Instance(new WebAssembly.Module(made), { f4: {
      keys: (modifiers, at) => this.sent.push([modifiers, ...bytes(at, 6)].filter((value, index) => !index || value).join(' ')),
      media: (usage) => this.sent.push(`media ${usage}`),
      mouse: (buttons, right, down, scroll) => this.sent.push(`mouse ${buttons} ${right} ${down} ${scroll}`),
      light: (key, colour, level) => { this.lights[key] = [colour, level]; },
      text: () => {}, random: () => 0, save: () => {}, load: () => 0,
    } }).exports;
    this.program.start();
  }
  run(ms, target) {
    for (; ms > 0; ms--) {
      this.travel = this.travel.map((mm, key) => mm + Math.sign(target[key] - mm) * Math.min(0.06, Math.abs(target[key] - mm)));
      this.program.ms(...this.travel);
    }
  }
  press(key, mm) {  // gives what was sent
    this.sent = [];
    this.run(150, [0, 1, 2, 3].map((one) => (one === key ? mm : 0)));
    this.run(100, [0, 0, 0, 0]);
    return this.sent;
  }
}

(async () => {
  const programs = {};
  for (const chip of [false, true]) {
    const tools = compilerFor(chip);
    const library = await tools.compile('library.c', block('f4_runtime.c') + block('libc.c'), '-fno-builtin');
    check(`library for ${chip ? 'the F4' : 'the simulator'}`, [library.messages, Boolean(library.made)], [[], true]);
    tools.setLibrary(library.made);
    for (const { name, text } of examples) {
      const result = await (chip ? tools.compile('main.c', text) : tools.build(text));
      check(`  ${name}`, [result.messages, Boolean(result.made)], [[], true]);
      if (!chip) programs[name] = result.made;
    }
  }
  let f4 = new F4(programs['AI coding keys']);
  check('Esc', f4.press(0, 3.5), ['0 41', '0']);
  check('Shift+Tab', f4.press(1, 3.5), ['2 43', '0']);
  check('Win+H', f4.press(2, 3.5), ['8 11', '0']);
  check('Enter', f4.press(3, 3.5), ['0 40', '0']);
  check('nothing at 1.6 mm', f4.press(3, 1.6), []);
  f4 = new F4(programs['Deep Enter']);
  check('Deep Enter at 2.8 mm', f4.press(3, 2.8), []);
  check('Deep Enter at 3.2 mm', f4.press(3, 3.2), ['0 40', '0']);
  f4 = new F4(programs['Two in one']);
  check('copy', f4.press(2, 2), ['1 6', '0']);
  check('cut', f4.press(2, 3.4), ['1 27', '0']);
  f4 = new F4(programs['Scroll and volume']);
  check('volume up', f4.press(3, 3.5).slice(0, 2), ['media 233', 'media 0']);
  f4 = new F4(programs['AI prompts']);
  check('a sentence', f4.press(3, 2).length, 2 * 'Continue with the next step. '.length);
  fs.rmSync(folder, { recursive: true, force: true });
  console.log(failures ? `${failures} FAILED` : 'All good');
  process.exitCode = failures ? 1 : 0;
})();
