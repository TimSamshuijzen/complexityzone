// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// build_firmware.js - builds the F4 firmware in Node, with the compiler and the worker of the page.
//
//   node build_firmware.js OUT [WORKERS] [SOURCE]
//
//   OUT      gets f4.elf and f4.bin
//   SOURCE   a source.tar.gz, or a folder of make_platform.sh. Without it, the one of the page.
'use strict';
const { execFileSync } = require('child_process');
const crypto = require('crypto');
const fs = require('fs');
const { Worker, isMainThread, parentPort } = require('worker_threads');
const { SITE, loadLLVM, startWorker } = require('./page.js');

async function main([out, count = '4', from = `${SITE}/firmware/source.tar.gz`]) {
  const begin = performance.now();
  const seconds = () => `${((performance.now() - begin) / 1000).toFixed(1)} s`;
  const archive = fs.statSync(from).isDirectory()
    ? execFileSync('tar', ['cf', '-', '-C', from, '--format=ustar', 'asflags', 'cflags', 'clang-res', 'newlib', 'rt', 'sources', 'w'], { maxBuffer: 1e9 })
    : fs.readFileSync(from);
  const module = await WebAssembly.compile(require('zlib').gunzipSync(fs.readFileSync(`${SITE}/compiler/llvm.wasm.gz`)));
  const workers = [], objects = [], warnings = [];
  const ask = (worker, message) => new Promise((resolve, reject) => {
    worker.removeAllListeners();
    worker.once('error', reject);
    worker.once('message', (answer) => {
      if (answer.made === null) reject(new Error(answer.messages.filter((text) => /error/i.test(text)).slice(0, 9).join('\n')));
      warnings.push(...(answer.messages ?? []).filter((text) => / warning: /.test(text)));
      resolve(answer);
    });
    worker.postMessage({ forFirmware: true, ...message });
  });
  let next = 0;
  await Promise.all(Array.from({ length: Number(count) }, async () => {
    const worker = new Worker(__filename);
    workers.push(worker);
    const { jobs } = await ask(worker, { url: 'compiler/', module, archive });
    while (next < jobs) { const job = next++; objects[job] = (await ask(worker, { job })).made; }
  }));
  console.log(`${objects.length} files compiled in ${seconds()} with ${count} workers, ${warnings.length} warnings`);
  if (process.env.WARNINGS) console.log([...new Set(warnings)].join('\n'));
  const { made: image, elf } = await ask(workers[0], { objects });
  workers.forEach((worker) => worker.terminate());
  fs.mkdirSync(out, { recursive: true });
  fs.writeFileSync(`${out}/f4.elf`, elf);
  fs.writeFileSync(`${out}/f4.bin`, image);
  console.log(`linked after ${seconds()}: f4.bin, ${image.length} bytes, SHA-256 ${crypto.createHash('sha256').update(image).digest('hex')}`);
}

if (isMainThread) main(process.argv.slice(2)).catch((error) => { console.log(error.message); process.exit(1); });
else {
  const work = startWorker(loadLLVM(), (answer) => parentPort.postMessage(answer));
  parentPort.on('message', (data) => work({ data }));
}
