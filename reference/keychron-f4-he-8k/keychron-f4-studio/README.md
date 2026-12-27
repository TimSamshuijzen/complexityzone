# Keychron F4 Studio: compiler and firmware build

Keychron F4 Studio (`src/f4studio/`) compiles C programs for the F4 in the page. This folder has the scripts that make its compiler, and a test that builds the complete F4 firmware with it.

The compiler is LLVM 23.1.5 (Clang, `ld.lld` and `wasm-ld`) as one WebAssembly program. It can make two kinds of programs:

- **ARM**, for the chip in the F4 (Cortex-M4F).
- **WebAssembly**, for the simulator in the page.

## Files

| File | What it does |
|---|---|
| `build_compiler.sh` | Builds the compiler in WSL, in `~/.cache/f4studio`. Takes about half an hour. |
| `build_compiler.sh site` | Puts the compiler in `src/f4studio/compiler/`, compressed. |
| `make_platform.sh` | Collects the source files, headers and options of the firmware. The QMK folder is only read. |
| `clang.patch` | Small changes in four files that Clang and its linker need. |
| `f4_libc.c` | The few C library functions that the firmware uses. |
| `build_firmware.js` | Builds the firmware with the browser compiler, in Node: `f4.bin`, `f4.elf` and `f4.map`. |
| `test_examples.js` | Compiles the examples of the page, for the simulator and for the F4's chip, and tries most of them. |

## The page

`src/f4studio/index.html` has the editor, the compiler and the simulator. Its parts are text blocks in that file:

- `f4.h`: the functions that a program can use.
- `f4_runtime.c` and `libc.c`: the code behind these functions, compiled together with each program. The page needs only eight functions from outside, `f4_host_...`. The simulator has them. The firmware needs the same eight to run a program on the F4.
- The examples, and the workers of the compiler and the simulator.

Programs run in the simulator only: the page cannot send them to the F4 yet. Test the examples with `node test_examples.js`.

## Build the firmware

First run `../keychron-f4-he-8k-qmk/build.sh` (the GCC build) and `build_compiler.sh`. Then, in WSL:

```bash
./make_platform.sh
node build_firmware.js ~/.cache/f4studio/out ~/.cache/f4studio/platform ~/.cache/f4studio/firmware 4
```

This takes about 20 seconds with 4 workers. These scripts do not write to the keypad.

## Results on 27 December 2026

| | GCC 14.2 | Clang in WebAssembly |
|---|---|---|
| Firmware size | 76,196 bytes | 87,776 bytes |
| RAM for data | 9,664 bytes | 9,204 bytes |
| Deepest stack in an interrupt | 104 bytes | 88 bytes |
| Deepest stack in the main loop | 644 bytes | 600 bytes |

The stack numbers follow direct calls only, not calls through function pointers.

Compared with the GCC build:

- The interrupt tables have the same handlers in the same places.
- All tables and variables with the same name start with the same data. This includes the key layout and the USB descriptions.
- 113 sizes, alignments and positions of data structures are the same, including those of the saved settings.
- There are no double-precision calculations, and nothing unlocks the option bytes of the chip.

The Clang build was flashed to the keypad on 27 December 2026 and read back without differences. It starts, Windows sees all its parts, the key layout and the four sensors read correctly, and all four keys and the lights work.

## Good to know

- `-fshort-enums` is necessary. GCC gives an enum the smallest type that fits, and Clang does not do that by itself. Without it, the layout of data structures is different.
- Clang starts a second program for assembly files, and a page cannot do that. `build_firmware.js` therefore does those files in two runs: first `-E`, then the assembly.
- QMK compiles `board.c` with an option of its own (`init_hooks.h`). `make_platform.sh` copies it.
