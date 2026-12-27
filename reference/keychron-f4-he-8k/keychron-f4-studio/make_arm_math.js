// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// make_arm_math.js - makes src/f4studio/compiler/arm-math.c: the functions that a program for the F4 needs for double
// and for 64-bit numbers, because the chip has no instructions for them. They come from compiler-rt, a part of LLVM.
//
//   node make_arm_math.js COMPILER BUILTINS      for example ~/.cache/f4studio/out .../llvm-project/compiler-rt/lib/builtins
//
// Each group is one run of the preprocessor. After that, all names that are only for one file get the number of the
// group, so that all groups fit in one file, without any #include.
'use strict';
const fs = require('fs');
const path = require('path');
const [compiler, builtins] = process.argv.slice(2);

const whole = (name) => `
#define fixint_t fixint_${name}
#define fixuint_t fixuint_${name}
#define __fixint ${name}_signed
#define __fixuint ${name}_unsigned
#include "${name}.c"
#undef fixint_t
#undef fixuint_t
#undef __fixint
#undef __fixuint
`;
const compare = ['eq', 'lt', 'le', 'ge', 'gt'].map((name) => `AEABI_RTABI int __aeabi_dcmp${name}(fp_t a, fp_t b) { return __${name}df2(a, b) ${{ eq: '==', lt: '<', le: '<=', ge: '>=', gt: '>' }[name]} 0; }`).join('\n');
const divide = (name, from) => `__attribute__((naked)) void ${name}(void) {
  __asm("push {r6, lr}\\n sub sp, #16\\n add r6, sp, #8\\n str r6, [sp]\\n bl ${from}\\n ldrd r2, r3, [sp, #8]\\n add sp, #16\\n pop {r6, pc}");
}`;
const GROUPS = [
  `${['fp_mode', 'adddf3', 'subdf3', 'muldf3', 'divdf3', 'comparedf2', 'floatsidf', 'floatunsidf', 'fixdfdi', 'fixunsdfdi', 'extendsfdf2'].map((name) => `#include "${name}.c"\n`).join('')}
   ${whole('fixdfsi')}${whole('fixunsdfsi')}${compare}`,
  '#include "floatdidf.c"\n#include "floatundidf.c"\n#include "truncdfsf2.c"',
  '#include "fixsfdi.c"\n#include "fixunssfdi.c"',
  '#include "floatdisf.c"',
  `#include "floatundisf.c"\n#include "udivmoddi4.c"\n#include "divmoddi4.c"\n${divide('__aeabi_uldivmod', '__udivmoddi4')}\n${divide('__aeabi_ldivmod', '__divmoddi4')}`,
];

(async () => {
  const createLLVM = require(`${compiler}/llvm.js`);
  const llvm = new WebAssembly.Module(fs.readFileSync(`${compiler}/llvm.wasm`));
  const headers = path.join(compiler, '../platform/clang');
  let text = `// arm-math.c - the functions for double and for 64-bit numbers that the chip of the F4 has no instructions for.
// Made by make_arm_math.js from compiler-rt, a part of LLVM 23.1.5 (https://llvm.org).
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception. The licence is in licences/LLVM-LICENSE.TXT.
`;
  for (const [index, group] of GROUPS.entries()) {
    const messages = [];
    const tool = await createLLVM({ thisProgram: 'llvm', print: (line) => messages.push(line), printErr: (line) => messages.push(line),
      instantiateWasm: (imports, done) => { WebAssembly.instantiate(llvm, imports).then((instance) => done(instance, llvm)); return {}; } });
    const copy = (from, to, wanted) => {
      tool.FS.mkdirTree(to);
      for (const name of fs.readdirSync(from)) if (wanted.test(name)) tool.FS.writeFile(`${to}/${name}`, fs.readFileSync(`${from}/${name}`));
    };
    copy(builtins, '/b', /\.(c|h|inc)$/);
    copy(headers, '/h', /^(std|limits|float|__std|__float)/);
    tool.FS.chdir('/b');
    tool.FS.writeFile('group.c', group);
    const code = tool.callMain(['clang', '--target=thumbv7em-none-eabihf', '-mcpu=cortex-m4', '-mfloat-abi=hard', '-mfpu=fpv4-sp-d16', '-ffreestanding',
      '-DCOMPILER_RT_ARMHF_TARGET', '-nostdinc', '-isystem', '/h', '-E', '-P', 'group.c', '-o', 'made.c']);
    if (code !== 0) throw new Error(messages.join('\n'));
    let made = tool.FS.readFile('made.c', { encoding: 'utf8' });
    const own = new Set();
    for (const [, name] of made.matchAll(/^\s*typedef [^;{]*?\b(\w+);/gm)) own.add(name);
    for (const [, name] of made.matchAll(/^\} (\w+);/gm)) own.add(name);  // the end of a typedef of a struct or union
    for (const [, name] of made.matchAll(/^\s*static [^;{(=]*?\b(\w+)\s*(?:\(|=)/gm)) own.add(name);
    for (const [, list] of made.matchAll(/^\s*enum \{([^}]*)\}/gm)) for (const [, name] of list.matchAll(/(\w+) =/g)) own.add(name);
    made = made.replace(/\b[A-Za-z_]\w*\b/g, (word) => (own.has(word) ? `${word}_${index + 1}` : word));
    text += `\n// ---- ${[...group.matchAll(/#include "(\w+)\.c"/g)].map(([, name]) => name).join(', ')} ----\n\n${made.trim()}\n`;
  }
  const out = path.join(__dirname, '../../../src/f4studio/compiler/arm-math.c');
  fs.writeFileSync(out, text);
  console.log(`${out}: ${text.length} bytes`);
})();
