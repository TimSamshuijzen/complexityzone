// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// test_loader.js - runs the program loader of the firmware in an emulator, without the F4. It compiles programs with the
// compiler of the page, sends them as the page does, and compares what they do with the same programs in the simulator.
// It also runs programs that make mistakes.
//
//   node test_loader.js QEMU F4.ELF [PART]
//
// QEMU: the command qemu-system-arm. F4.ELF: made with loader/test_main.c (README.md)
// PART: same, mistakes or keep. Without it, all of them. They do not need each other, so they can run at the same time.
'use strict';
const { spawn } = require('child_process');
const fs = require('fs');
const { block, examples, startCompiler, check, finish } = require('./page.js');

const [STATUS, BEGIN, DATA, START, STOP, FORGET, TEXT] = [1, 2, 3, 4, 5, 6, 7];
const words = (...values) => [...new Uint8Array(new Uint32Array(values).buffer)];
const word = (bytes, at) => new DataView(Uint8Array.from(bytes).buffer).getUint32(at, true);

function crc32(bytes) {
  let crc = -1;
  for (const byte of bytes) {
    crc ^= byte;
    for (let bit = 0; bit < 8; bit++) crc = crc >>> 1 ^ (crc & 1 ? 0xEDB88320 : 0);
  }
  return ~crc >>> 0;
}

class Emulator {
  constructor(qemu, elf) {
    this.process = spawn(qemu, ['-M', 'netduinoplus2', '-nographic', '-monitor', 'none', '-serial', 'none', '-semihosting-config', 'enable=on,target=native', '-kernel', elf]);
    this.lines = [];
    this.bad = [];
    this.now = 0;
    let rest = '';
    const take = (data) => {
      const lines = (rest + data).split('\n');
      rest = lines.pop();
      for (const line of lines) {
        if (line === 'done' || line === 'ready') { this.finished(this.lines); this.lines = []; }
        else if (/^(keys|media|mouse|light|answer|clear|erase|normal|interrupts|via)\b/.test(line)) this.lines.push(line);
        else this.bad.push(line);
      }
    };
    this.process.stderr.on('data', take);
    this.process.stdout.on('data', take);
    this.ready = new Promise((resolve) => { this.finished = resolve; });
  }
  send(name, bytes = []) {  // gives the lines that come back
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error(`no answer to ${name}. ${this.bad.join(' | ')} ${this.lines.join(' | ')}`)), 20000);
      this.finished = (lines) => { clearTimeout(timer); resolve(lines); };
      this.process.stdin.write(Uint8Array.from([name.charCodeAt(0), ...bytes]));
    });
  }
  async ask(command, bytes = []) {  // gives the answer and the other lines
    const message = [0xF4, command, ...bytes];
    const lines = await this.send('H', [...message, ...Array(32 - message.length).fill(0)]);
    const answer = lines.find((line) => line.startsWith('answer '));
    return { answer: answer && [...Buffer.from(answer.slice(7), 'hex')], lines: lines.filter((line) => line !== answer) };
  }
  async start(made, { id = 1, keep = 0, crc, size } = {}) {
    const program = Uint8Array.from(made);
    new DataView(program.buffer).setUint32(4, id, true);
    await this.ask(BEGIN);
    for (let block = 0; block * 28 < program.length; block++) {
      const part = program.subarray(block * 28, block * 28 + 28);
      await this.ask(DATA, [block & 255, block >> 8, ...part]);
    }
    return this.ask(START, [0, 0, ...words(size ?? program.length, crc ?? crc32(program)), keep]);
  }
  async text() {
    let text = '';
    for (;;) {
      const { answer } = await this.ask(TEXT);
      text += Buffer.from(answer.slice(3, 3 + answer[2])).toString('latin1');
      if (answer[2] < 29) return text;
    }
  }
  async pass(ms, travels) {
    if (travels) await this.send('T', travels);
    this.now += ms;
    return this.send('M', [ms & 255, ms >> 8]);
  }
  async plug(ms = 0) {
    await this.send('P');
    this.now = 0;
    if (ms) await this.pass(ms);
  }
  async state() { return (await this.ask(STATUS)).answer; }
}

// The same program in the simulator, with the same travel and the same random numbers.
class Simulator {
  constructor(made, now, saved = {}) {
    this.lines = [];
    this.text = '';
    this.lights = [[0, 0], [0, 0], [0, 0], [0, 0]];
    const bytes = (at, length) => Buffer.from(this.program.memory.buffer, at, length);
    const hex = (...values) => Buffer.from(values.map((value) => value & 255)).toString('hex');
    let random = now << 16 || 1;
    this.program = new WebAssembly.Instance(new WebAssembly.Module(made), { f4: {
      keys: (modifiers, at) => this.lines.push(`keys ${hex(modifiers, ...bytes(at, 6))}`),
      media: (usage) => this.lines.push(`media ${hex(usage, usage >> 8)}`),
      mouse: (buttons, right, down, scroll) => this.lines.push(`mouse ${hex(buttons, right, down, -scroll)}`),
      light: (key, colour, level) => { this.lights[key] = [colour, level]; },
      text: (at, length) => { this.text += `${bytes(at, length).toString('latin1')}\n`; },
      random: () => {
        random ^= random << 13;
        random ^= random >>> 17;
        random ^= random << 5;
        return random;
      },
      save: (slot, value) => { saved[slot] = value; }, load: (slot) => saved[slot] ?? 0,
    } }).exports;
    this.program.start();
  }
  pass(ms, travels) {
    const mm = travels.map((travel) => (travel >= 33 * 6 ? 3.5 : travel / 60));
    while (ms--) this.program.ms(...mm);
  }
  light() {
    return this.lights.map(([colour, level], key) => `light ${Buffer.from([key, ...[16, 8, 0].map((shift) => Math.trunc((colour >> shift & 255) * level / 255))]).toString('hex')}`);
  }
}

// ---- The programs ----

const MATHS = String.raw`#include <f4.h>
#include <stdio.h>
#include <math.h>
#include <string.h>
static void show(const char *name, double x) { union { double d; unsigned u[2]; } v = {x}; f4_print("%s %08x%08x", name, v.u[1], v.u[0]); }
static void show64(const char *name, long long x) { f4_print("%s %08x%08x", name, (unsigned)(x >> 32), (unsigned)x); }
static const double D[] = {(double)0.0L, (double)-0.0L, (double)1.0L, (double)-2.5L, (double)3.14159265358979L, (double)1e300L * 1e5, 1e-300L * 1e-15, (double)4e9L, (double)-7.9e18L, (double)1.7e19L, 1e40L};
static const long long L[] = {0, 1, -1, 7, -1000000007LL, 0x7FFFFFFFFFFFFFFFLL, -0x7FFFFFFFFFFFFFFFLL - 1, 0x123456789ABCDEFLL, 4294967296LL};
static volatile int turn;
void loop(void) {
  int i = turn / 16, j = turn % 16;
  turn++;
  if (i < 11 && j < 11) {
    volatile double a = D[i], b = D[j];
    show("add", a + b); show("sub", a - b); show("mul", a * b);
    if (b != 0 && !(a != a)) show("div", a / b);
    f4_print("compare %d %d %d %d %d %d", a < b, a <= b, a == b, a != b, a > b, a >= b);
    float f = (float)a; show("float", f);
    if (a > -9.2e18L && a < 9.2e18L) show64("long", (long long)a);
    if (a > -1 && a < 1.8e19L) show64("unsigned long", (long long)(unsigned long long)a);
    if (a > -2.1e9L && a < 2.1e9L) f4_print("int %d", (int)a);
    if (a > -1 && a < 4.2e9L) f4_print("unsigned %u", (unsigned)a);
    if (f > -9.2e18f && f < 9.2e18f) show64("float to long", (long long)f);
    if (f > -1 && f < 1.8e19f) show64("float to unsigned long", (long long)(unsigned long long)f);
  } else if (i < 9 && j >= 11) {
    for (int k = 0; k < 9; k++) if (k % 5 == j - 11) {
      volatile long long a = L[i], b = L[k];
      show64("multiply", (long long)((unsigned long long)a * (unsigned long long)b));
      if (b && !(b == -1 && a < -0x7FFFFFFFFFFFFFFFLL)) { show64("divide", a / b); show64("rest", a % b); }
      if (b) { show64("unsigned divide", (unsigned long long)a / b); show64("unsigned rest", (unsigned long long)a % b); }
      show("to double", a); show("unsigned to double", (unsigned long long)a);
      show("to float", (float)a); show("unsigned to float", (float)(unsigned long long)a);
      show("int to double", (int)a); show("unsigned int to double", (unsigned)a);
    }
  } else if (i < 16) {
    float x = (turn - 100) * 0.37f;
    char text[64];
    f4_print("%.4f %.4f %.4f %.4f %.4f", sinf(x), cosf(x), tanf(x), atanf(x), atan2f(x, 2));
    f4_print("%.4f %.4f %.4f %.4f", expf(x / 9), logf(fabsf(x) + 1), powf(1.1f, x), fmodf(x, 3));
    f4_print("%f %.1f %5d|%-5d|%05d %x %s %c", x, x, turn, turn, turn, turn, "text", 'c');
    char big[300]; memset(big, turn, sizeof big); memmove(big + 3, big, 200); memcpy(text, big + 5, 60); f4_print("%d %d", text[9], big[299]);
  }
}`;

const all = (what) => `#include <f4.h>
#include <stdlib.h>
#include <string.h>
static volatile int zero = 0, sink;
static int deep(int n) { volatile char room[100]; room[n % 100] = 1; return deep(n + 1) + room[5]; }
static unsigned *volatile at;
void loop(void) { if (f4_ms() == 1) f4_tap(KEY_A); if (f4_ms() == 20) { f4_print("now"); f4_press(KEY_B); } if (f4_ms() == 60) { f4_print("again"); (void)deep; ${what} } }`;
const use = (address, how = '*at = 1;') => all(`at = (unsigned *)${address}; ${how}`);
const CRASHED = 2, HANGS = 3, RUNNING = 1;
const MISTAKES = [  // name, program, state, bits that CFSR must have, address
  ['division by zero', all('sink = 5 / zero;'), CRASHED, 1 << 25],
  ['the stack is full', all('sink = deep(1);'), CRASHED, null, (address) => address === 0 || (address >= 0x20007000 && address < 0x20008000)],
  ['writes at 0', use(0), CRASHED, 0x82, 0],
  ['reads at 0', use(0, 'sink = *at;'), CRASHED, 0x82, 0],
  ['writes in the RAM of the firmware', use('0x20000100'), CRASHED, 0x82, 0x20000100],
  ['reads the RAM of the firmware', use('0x20007FFC', 'sink = *at;'), CRASHED, 0x82, 0x20007FFC],
  ['writes after its memory', use('0x20018000'), CRASHED, 0x82, 0x20018000],
  ['writes in the flash', use('0x08000000'), CRASHED, 0x82, 0x08000000],
  ['the flash controller', use('0x40023C04'), CRASHED, 0x82, 0x40023C04],
  ['the option bytes', use('0x1FFFC000'), CRASHED, 0x82, 0x1FFFC000],
  ['the memory protection', use('0xE000ED94', '*at = 0;'), CRASHED, 0x8200, 0xE000ED94],
  ['a wild jump', all('((void (*)(void))0x20000101)();'), CRASHED, 0x1],
  ['a jump into its own text', all('static const char x[] = "\\xff\\xff\\xff\\xff\\xff\\xff\\xff"; ((void (*)(void))((unsigned)x | 1))();'), CRASHED, 0x10000],
  ['a jump into the firmware', all('((void (*)(void))(*(unsigned *)0x08000004))();'), CRASHED],
  ['an unknown instruction', all('__asm("udf #0");'), CRASHED, 0x10000],
  ['a breakpoint', all('__asm("bkpt #0");'), CRASHED],
  ['svc 0', all('__asm("svc #0");'), CRASHED],
  ['svc 5', all('__asm("svc #5");'), CRASHED],
  ['an endless loop', all('for (;;) sink++;'), HANGS],
  ['an endless loop with floats', all('for (volatile float x = 1;;) x = x * 1.01f + 1;'), HANGS],
  ['an endless loop without interrupts', all('__asm("cpsid i\\n movs r0, #255\\n msr basepri, r0\\n msr faultmask, r0" ::: "r0"); for (;;) sink++;'), HANGS],
  ['the stack pointer in the firmware', all('__asm("movw r0, #0x1000\\n movt r0, #0x2000\\n mov sp, r0\\n 1: b 1b");'), CRASHED],
  ['the stack pointer just above the firmware', all('__asm("movw r0, #0x8070\\n movt r0, #0x2000\\n mov sp, r0\\n 1: b 1b");'), CRASHED, 0x8],
  ['changes all registers', all('__asm("mov r4, #1\\n mov r5, r4\\n mov r6, r4\\n mov r7, r4\\n mov r8, r4\\n mov r9, r4\\n mov r10, r4\\n mov r11, r4\\n vmov s16, r4\\n vmov s23, r4\\n vmov s31, r4\\n movw r0, #0xA000\\n movt r0, #0x2000\\n mov sp, r0\\n sub sp, #64\\n svc #1");'), CRASHED],
  ['tries to get rights', all('__asm("mov r0, #0\\n msr control, r0\\n isb" ::: "r0"); at = (unsigned *)0x20000100; *at = 1;'), CRASHED, 0x82, 0x20000100],
];

(async () => {
  const [qemu, elf, part] = process.argv.slice(2);
  const parts = part ? [part] : ['same', 'mistakes', 'keep'];
  const compile = await startCompiler();
  const make = async (text) => {
    const { made, messages } = await compile(text, true);
    if (!made) throw new Error(messages.join('\n'));
    return made;
  };
  check('f4_link.h of the page and of the firmware', block('f4_link.h'), fs.readFileSync(`${__dirname}/loader/f4_link.h`, 'utf8'));
  const emulator = new Emulator(qemu, elf);
  await emulator.ready;
  async function same() {
    const answer = (await emulator.ask(STATUS)).answer;
    check('status', answer.slice(0, 7), [0xF4, STATUS, 1, 0, 0, 0, 0]);
    check('normal keys', await emulator.send('K'), ['normal keys 01']);
    check('a message for VIA', (await emulator.send('H', [0x30, ...Array(31).fill(7)])), [`via 30${'07'.repeat(31)}`]);
    for (const { name, text } of [...examples, { name: 'Calculations', text: MATHS }]) {
      const made = await make(text);
      const began = await emulator.start(made, { id: 100 });
      const other = new Simulator((await compile(text)).made, emulator.now);
      let lines = began.lines, output = '', seed = 7;
      const next = (n) => (seed = (seed * 1103515245 + 12345) % 2147483648) >> 8 % n && (seed >> 8) % n;
      const travels = [0, 0, 0, 0];
      for (let part = 0; part < 260; part++) {
        // Keys go down and up, by themselves and together, in steps of a few ms.
        const key = next(4), depth = [0, 0, 60, 120, 170, 198, 210][next(7)];
        travels[key] = Math.abs(travels[key] - depth) > 60 ? (travels[key] + depth) >> 1 : depth;
        const ms = name === 'Calculations' ? 1 : 1 + next(60);
        lines.push(...await emulator.pass(ms, travels));
        other.pass(ms, travels);
        output += await emulator.text();
      }
      check(`${name}: runs`, (await emulator.state()).slice(3, 7), [RUNNING, 0, 0, 0]);
      check(`${name}: ${other.lines.length} messages`, lines.filter((line) => line !== 'clear'), other.lines);
      check(`${name}: ${other.text.length} characters of text`, output, other.text);
      check(`${name}: lights`, await emulator.send('L'), other.light());
    }
    check('no normal keys', await emulator.send('K'), ['normal keys 00']);
    const stopped = await emulator.ask(STOP);
    check('stop', [stopped.answer[1], stopped.lines.slice(0, 3)], [STOP, [`keys ${'00'.repeat(7)}`, 'media 0000', 'mouse 00000000']]);
    check('normal keys again', [await emulator.send('K'), await emulator.send('L'), await emulator.pass(50)], [['normal keys 01'], [], []]);
  }

  async function mistakes() {
    for (const [name, text, state, bits, address] of MISTAKES) {
      await emulator.start(await make(text));
      const lines = await emulator.pass(100, [0, 0, 0, 0]);
      const status = await emulator.state(), cause = word(status, 8), where = word(status, 12);
      const good = status[3] === state && (!bits || (cause & bits) === bits) && (address === undefined || (typeof address === 'function' ? address(where) : where === address));
      check(name, good || { state: status[3], cause: cause.toString(16), where: where.toString(16) }, true);
      if (lines.at(-1) !== 'clear' || !lines.includes(`keys 0005${'00'.repeat(5)}`) || lines.at(-4) !== `keys ${'00'.repeat(7)}`) check(`${name}: releases the keys`, lines, []);
      if (await emulator.text() !== 'now\nagain\n') check(`${name}: text`, false, true);
      if ((await emulator.pass(50)).length) check(`${name}: stays stopped`, false, true);
    }
    const inSetup = await make('#include <f4.h>\nvoid setup(void) { f4_print("start"); for (;;) {} }\nvoid loop(void) {}');
    await emulator.start(inSetup);
    check('an endless loop in setup()', [(await emulator.state())[3], await emulator.text()], [HANGS, 'start\n']);
  }

  async function keep() {
    // ---- The transfer ----
    const simple = await make('#include <f4.h>\nvoid setup(void) { f4_print("%d %d", f4_load(0), f4_load(3)); }\nvoid loop(void) { if (f4_pushed(0, 1.7f)) f4_save(0, f4_load(0) + 1); if (f4_pushed(1, 1.7f)) f4_save(3, -5); }');
    check('a wrong CRC', (await emulator.start(simple, { crc: 5 })).answer[2], 1);
    check('too large', (await emulator.start(simple, { size: 0x10000000 })).answer[2], 1);
    check('too small', (await emulator.start(simple, { size: 0 })).answer[2], 1);
    check('no program', (await emulator.start(new Uint8Array(2000))).answer[2], 1);
    check('nothing runs', (await emulator.state())[3], 0);
    check('an unknown command', (await emulator.ask(99)).answer.slice(0, 2), [0xF4, 0xFF]);

    // ---- Kept programs and numbers ----
    const press = async (key) => { await emulator.pass(20, [0, 1, 2, 3].map((one) => (one === key ? 210 : 0))); return emulator.pass(20, [0, 0, 0, 0]); };
    let began = await emulator.start(simple, { id: 8, keep: 1 });
    check('keep', [began.answer[2], began.lines.filter((line) => line.startsWith('erase')).length > 0, (await emulator.state()).slice(3, 5)], [0, true, [RUNNING, 1]]);
    await press(0); await press(0); await press(1);
    check('no write in the first 10 s', (await emulator.pass(1000)).filter((line) => line.startsWith('erase')), []);
    await emulator.pass(11000);
    await emulator.plug(900);
    check('not started yet', (await emulator.state()).slice(3, 5), [0, 0]);
    await emulator.pass(200);
    check('starts when plugged in, with its numbers', [(await emulator.state()).slice(3, 5), await emulator.text()], [[RUNNING, 1], '2 -5\n']);
    await emulator.send('P');
    emulator.now = 0;
    await emulator.pass(1200, [0, 0, 0, 210]);
    check('not with the front right key down', (await emulator.state()).slice(3, 5), [0, 1]);
    await emulator.pass(1000, [0, 0, 0, 0]);
    check('and also not later', (await emulator.state()).slice(3, 5), [0, 1]);
    let erased = 0;
    for (let round = 0; round < 70; round++) {
      await emulator.start(simple, { id: 9 });
      if (await emulator.text() !== `${round} 0\n`) check(`numbers of program 9, round ${round}`, false, true);
      await press(0);
      erased += (await emulator.ask(STOP)).lines.filter((line) => line.startsWith('erase')).length;
    }
    check('70 records: the sector was erased', erased, 2);
    await emulator.plug(1200);
    check('the numbers of the kept program are still there', await emulator.text(), '2 -5\n');
    const large = await make('#include <f4.h>\nstatic const char big[36000] = {1, 2, 3};\nvoid setup(void) { int sum = 0; for (int i = 0; i < 36000; i++) sum += big[i]; f4_print("%d", sum); }\nvoid loop(void) {}');
    began = await emulator.start(large, { id: 10, keep: 1 });
    check(`keep a program of ${large.length} bytes`, [began.answer[2], await emulator.text()], [0, '6\n']);
    await emulator.plug(1200);
    check('and start it', [(await emulator.state()).slice(3, 5), await emulator.text()], [[RUNNING, 1], '6\n']);
    await emulator.ask(FORGET);
    check('remove: it runs on', (await emulator.state()).slice(3, 5), [RUNNING, 0]);
    await emulator.plug(1200);
    check('and does not start again', (await emulator.state()).slice(3, 5), [0, 0]);

    // ---- Much text ----
    const chatty = await make('#include <f4.h>\nvoid loop(void) { f4_print("line %d", f4_ms()); }');
    await emulator.start(chatty);
    await emulator.pass(1000);
    const status = await emulator.state(), lines = (await emulator.text()).split('\n');
    check('much text: whole lines, the last ones', [status[6], lines.at(-1), lines.at(-2), lines.slice(0, -1).every((line, index) => line === `line ${1000 - lines.length + 2 + index}`), lines.length > 180], [1, '', 'line 1000', true, true]);
  }

  try {
    if (parts.includes('same')) await same();
    if (parts.includes('mistakes')) await mistakes();
    if (parts.includes('keep')) await keep();
    console.log(`${word(Buffer.from((await emulator.send('I'))[0].slice(11), 'hex'), 0)} interrupts from "USB" in the last part`);
    check('no wrong state, memory, registers or flash', emulator.bad, []);
  } catch (error) { check('the test', error.stack, ''); }
  emulator.process.kill('SIGKILL');
  finish();
})();
