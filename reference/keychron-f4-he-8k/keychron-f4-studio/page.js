// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// page.js - for the tests: takes f4.h, the library, the examples and the compiler worker out of the page
// (src/f4studio/index.html), and runs that worker in Node. build_firmware.js uses it too.
'use strict';
const fs = require('fs');
const os = require('os');
const path = require('path');

const SITE = path.join(__dirname, '../../../src/f4studio');
const page = fs.readFileSync(`${SITE}/index.html`, 'utf8').replace(/\r\n/g, '\n');
const blocks = [...page.matchAll(/<script type="text\/plain"(?: id="([^"]+)")?( data-\w+)?>\n([\s\S]*?)<\/script>/g)]
  .map(([, id, kind, text]) => ({ id, kind: kind?.trim(), text }));
const block = (id) => blocks.find((one) => one.id === id).text;
const examples = blocks.filter((one) => one.kind === 'data-example').map(({ text }) => ({ name: /^\/\/ (.*)/.exec(text)[1], text }));

function loadLLVM() {
  const folder = fs.mkdtempSync(path.join(os.tmpdir(), 'f4studio-'));
  fs.copyFileSync(`${SITE}/compiler/llvm.js`, `${folder}/llvm.js`);  // away from a package.json that could change its type
  const createLLVM = require(`${folder}/llvm.js`);
  fs.rmSync(folder, { recursive: true });
  return createLLVM;
}

// The worker of the page. It gives the function that takes its messages.
const startWorker = (createLLVM, postMessage) =>
  new Function('createLLVM', 'importScripts', 'fetch', 'postMessage', `let onmessage; ${block('compiler-worker.js')}; return onmessage;`)(
    createLLVM, () => {}, async (url) => new Response(fs.readFileSync(url)), postMessage);

// Starts the compiler. It gives a function that compiles a program for the simulator or for the F4.
async function startCompiler() {
  let answer;
  const worker = startWorker(loadLLVM(), (message) => { if (!message.progress) answer(message); });
  const ask = (data) => new Promise((resolve) => { answer = resolve; worker({ data }); });
  const ready = await ask({
    url: `${SITE}/compiler/`, library: block('f4_runtime.c') + block('libc.c'), device: block('f4_device.c'), linkerScript: block('f4.ld'),
    headers: Object.fromEntries(blocks.filter((one) => one.kind === 'data-header').map(({ id, text }) => [`/f4/${id}`, text])),
  });
  if (!ready.ready) throw new Error(ready.failed);
  return (text, forF4) => ask({ text, forF4 });
}

let failures = 0;
function check(name, got, want) {
  const good = JSON.stringify(got) === JSON.stringify(want);
  if (!good) failures++;
  console.log(`${good ? 'ok    ' : 'FAILED'} ${name}${good ? '' : `: ${JSON.stringify(got)}, not ${JSON.stringify(want)}`}`);
}
function finish() {
  console.log(failures ? `${failures} FAILED` : 'All good');
  process.exitCode = failures ? 1 : 0;
}

module.exports = { SITE, block, examples, loadLLVM, startWorker, startCompiler, check, finish };
