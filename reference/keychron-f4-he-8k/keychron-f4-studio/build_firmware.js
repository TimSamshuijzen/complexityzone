// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// build_firmware.js - builds the F4 firmware with the browser compiler, in the way the page does it: one
// loaded compiler, a new instance of it for each file, all files in memory, and a number of workers.
//
//   node build_firmware.js COMPILER PLATFORM OUT [WORKERS] [SOURCES]
//
//   COMPILER  the folder with llvm.js and llvm.wasm
//   PLATFORM  the folder that make_platform.sh makes
//   OUT       gets f4.elf, f4.bin and f4.map
//   SOURCES   another list of files to compile, for test_loader.js
'use strict';
const fs = require('fs');
const path = require('path').posix;
const { Worker, isMainThread, parentPort, workerData } = require('worker_threads');

// -fshort-enums: GCC gives an enum the smallest type that fits, and the layout of the saved settings and of the
// USB messages depends on it.
const TARGET = ['--target=thumbv7em-none-eabihf', '-fshort-enums', '-fno-color-diagnostics', '-fmessage-length=0', '-resource-dir', '/clang-res', '-nostdlibinc', '-isystem', '/newlib'];
const CPU = ['-mcpu=cortex-m4', '-mthumb', '-mfloat-abi=hard', '-mfpu=fpv4-sp-d16'];
const objectOf = (index) => `/out/${index}.o`;

// Runs one tool. It gives the exit code, the messages, and the files that it was asked for.
async function run(createLLVM, module, files, args, wanted) {
  const messages = [];
  const llvm = await createLLVM({
    thisProgram: 'llvm',
    print: (text) => messages.push(text),
    printErr: (text) => messages.push(text),
    instantiateWasm: (imports, done) => {
      WebAssembly.instantiate(module, imports).then((instance) => done(instance, module));
      return {};
    },
  });
  const folders = new Set(['/', '/tmp']);
  for (const [name, bytes] of files) {
    const folder = path.dirname(name);
    if (!folders.has(folder)) { llvm.FS.mkdirTree(folder); folders.add(folder); }
    llvm.FS.writeFile(name, bytes);
  }
  if (!folders.has('/out')) llvm.FS.mkdirTree('/out');
  llvm.FS.mkdirTree('/w');
  llvm.FS.chdir('/w');
  let code;
  try { code = llvm.callMain(args); } catch (error) { code = error.status ?? String(error); }
  const made = {};
  if (code === 0) for (const name of wanted) made[name] = llvm.FS.readFile(name);
  return { code, messages, made };
}

// The words of a file with compiler options, with the quotes as a shell reads them.
function words(text) {
  return [...text.matchAll(/(?:\\.|"(?:\\.|[^"])*"|[^\s"\\])+/g)]
    .map(([word]) => word.replace(/\\(.)|"/g, (all, character) => character ?? ''));
}

function readTree(from, to, files = new Map()) {
  for (const entry of fs.readdirSync(from, { withFileTypes: true })) {
    const name = `${from}/${entry.name}`;
    if (fs.statSync(name).isDirectory()) readTree(name, `${to}/${entry.name}`, files);
    else files.set(`${to}/${entry.name}`, fs.readFileSync(name));
  }
  return files;
}

// The bytes for the flash: the parts of the ELF file that are loaded, at their load addresses.
function flashImage(elf, base) {
  const view = new DataView(elf.buffer, elf.byteOffset, elf.byteLength);
  const parts = [];
  for (let i = 0, at = view.getUint32(28, true); i < view.getUint16(44, true); i++, at += view.getUint16(42, true)) {
    const [type, offset, , physical, size] = [0, 4, 8, 12, 16].map((field) => view.getUint32(at + field, true));
    if (type === 1 && size > 0) parts.push({ start: physical - base, bytes: elf.subarray(offset, offset + size) });
  }
  const image = new Uint8Array(Math.max(...parts.map((part) => part.start + part.bytes.length))).fill(0xFF);
  for (const part of parts) image.set(part.bytes, part.start);
  return image;
}

async function work({ compiler, platform, module }) {
  const createLLVM = require(`${compiler}/llvm.js`);
  const files = readTree(`${platform}/w`, '/w');
  readTree(`${platform}/newlib`, '/newlib', files);
  readTree(`${platform}/clang`, '/clang-res/include', files);
  readTree(`${platform}/rt`, '/rt', files);
  parentPort.on('message', async ({ index, args, assembly }) => {
    const start = performance.now();
    // For an assembly file, clang would start one program for its #include and #define lines and another one
    // for the assembly. A page has no second program: these are two runs.
    const text = `/out/${index}.s`;
    let result = assembly ? await run(createLLVM, module, files, ['clang', ...args, '-E', '-o', text], [text]) : { code: 0 };
    if (result.code === 0) {
      const input = assembly ? new Map([[text, result.made[text]]]) : files;
      const last = assembly ? ['clang', ...TARGET, ...CPU, '-c', text] : ['clang', ...args, '-c'];
      result = await run(createLLVM, module, input, [...last, '-o', objectOf(index)], [objectOf(index)]);
    }
    parentPort.postMessage({ index, ms: performance.now() - start, ...result });
  });
  parentPort.postMessage({ ready: true });
}

async function main([compiler, platform, out, count = '4', sources = `${platform}/sources`]) {
  const read = (name) => fs.readFileSync(`${platform}/${name}`, 'utf8');
  const cflags = words(read('cflags'));
  const asflags = words(read('asflags')).filter((flag) => !/^-Wa,|^-mno-thumb-interwork$|^-fsingle-precision/.test(flag));
  const jobs = fs.readFileSync(sources, 'utf8').trim().split('\n').map((line) => {
    const [file, ...own] = line.split(' ');   // a source file, and the options that are only for that file
    return { file, flags: [...(file.endsWith('.S') ? asflags : cflags), ...own] };
  });
  jobs.push({ file: '/rt/f4_libc.c', flags: [...CPU, '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections'] });
  for (const file of ['arm/aeabi_uldivmod.S', 'udivmoddi4.c'])
    jobs.push({ file: `/rt/builtins/${file}`, flags: [...CPU, '-Os', '-ffunction-sections', '-DCOMPILER_RT_ARMHF_TARGET'] });
  jobs.forEach((job) => { job.args = [...TARGET, ...job.flags, job.file]; });

  const begin = performance.now();
  const module = await WebAssembly.compile(fs.readFileSync(`${compiler}/llvm.wasm`));
  const objects = new Map();
  const failed = [];
  const texts = [];
  let next = 0, warnings = 0, slowest = 0, sum = 0;
  await Promise.all(Array.from({ length: Number(count) }, () => new Promise((resolve, reject) => {
    const worker = new Worker(__filename, { workerData: { compiler, platform, module } });
    const give = () => {
      if (next < jobs.length) { const index = next++; worker.postMessage({ index, args: jobs[index].args, assembly: jobs[index].file.endsWith('.S') }); }
      else { worker.terminate(); resolve(); }
    };
    worker.on('error', reject);
    worker.on('message', ({ ready, index, code, messages, made, ms }) => {
      if (!ready) {
        sum += ms; slowest = Math.max(slowest, ms);
        const found = messages.filter((text) => / warning: /.test(text));
        warnings += found.length;
        texts.push(...found);
        if (code === 0) objects.set(objectOf(index), made[objectOf(index)]);
        else failed.push(`${jobs[index].file} (${code})\n  ${messages.filter((text) => /error/i.test(text)).slice(0, 4).join('\n  ')}`);
      }
      give();
    });
  })));
  console.log(`${objects.size} of ${jobs.length} files compiled in ${((performance.now() - begin) / 1000).toFixed(1)} s with ${count} workers;`
    + ` ${(sum / jobs.length).toFixed(0)} ms per file, slowest ${slowest.toFixed(0)} ms, ${warnings} warnings`);
  if (process.env.WARNINGS) console.log([...new Set(texts)].join('\n'));
  if (failed.length) { console.log(failed.join('\n')); process.exit(1); }

  const start = performance.now();
  const files = readTree(`${platform}/w`, '/w');
  for (const [name, bytes] of objects) files.set(name, bytes);
  const { code, messages, made } = await run(require(`${compiler}/llvm.js`), module, files, [
    'ld.lld', '-T', 'lib/chibios-contrib/os/common/startup/ARMCMx/compilers/GCC/ld/AT32F405xB.ld',
    '-L', 'lib/chibios/os/common/startup/ARMCMx/compilers/GCC/ld', '--gc-sections',
    '--defsym=__process_stack_size__=0x2000', '--defsym=__main_stack_size__=0x400', '-Map=/out/f4.map',
    ...jobs.map((job, index) => objectOf(index)), '-o', '/out/f4.elf',
  ], ['/out/f4.elf', '/out/f4.map']);
  if (messages.length) console.log(messages.slice(0, 60).join('\n'));
  if (code !== 0) { console.log(`ld.lld: ${code}`); process.exit(1); }
  const image = flashImage(made['/out/f4.elf'], 0x08000000);
  fs.mkdirSync(out, { recursive: true });
  fs.writeFileSync(`${out}/f4.elf`, made['/out/f4.elf']);
  fs.writeFileSync(`${out}/f4.map`, made['/out/f4.map']);
  fs.writeFileSync(`${out}/f4.bin`, image);
  console.log(`linked in ${((performance.now() - start) / 1000).toFixed(1)} s: f4.bin, ${image.length} bytes`);
}

if (isMainThread) main(process.argv.slice(2)); else work(workerData);
