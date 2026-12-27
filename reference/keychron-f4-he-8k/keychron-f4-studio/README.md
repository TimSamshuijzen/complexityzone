# Keychron F4 Studio: compiler and firmware build

Keychron F4 Studio (`src/f4studio/`) compiles C programs for the F4 in the page. This folder has the scripts that make its compiler, and the firmware that runs these programs on the F4.

The compiler is LLVM 23.1.5 (Clang, `ld.lld` and `wasm-ld`) as one WebAssembly program. It can make two kinds of programs:

- **ARM**, for the chip in the F4 (Cortex-M4F): the firmware, and the programs that the page sends to the F4.
- **WebAssembly**, for the simulator in the page.

## Files

| File | What it does |
|---|---|
| `build_compiler.sh` | Builds the compiler in WSL, in `~/.cache/f4studio`. Takes about half an hour. |
| `build_compiler.sh site` | Puts the compiler in `src/f4studio/compiler/`, compressed. |
| `make_arm_math.js` | Makes `src/f4studio/compiler/arm-math.c`: calculations with `double` and 64-bit numbers, which the chip has no instructions for. |
| `make_platform.sh` | Collects the source files, headers and options of the firmware, and adds the program loader. The QMK folder is only read. |
| `make_platform.sh site` | Also packs them for the page: `src/f4studio/firmware/source.tar.gz`. |
| `source-readme.txt` | The README in that archive. |
| `loader/` | The program loader: see below. |
| `clang.patch` | Small changes in four files that Clang and its linker need. |
| `f4_libc.c` | The few C library functions that the firmware uses. |
| `build_firmware.js` | Builds the firmware in Node, with the compiler and the worker of the page: `f4.bin` and `f4.elf`. |
| `test_examples.js` | Compiles the examples of the page, for the simulator and for the F4, and tries most of them in the simulator. |
| `test_loader.js` | Runs the program loader in an emulator, without the F4. |
| `page.js` | For these tests and `build_firmware.js`: takes the text blocks and the compiler worker out of the page. |

## The page

`src/f4studio/index.html` has the editor, the compiler and the simulator. Its parts are text blocks in that file:

- `f4.h`: the functions that a program can use.
- `f4_runtime.c` and `libc.c`: the code behind these functions, compiled together with each program. They need only eight functions from outside, `f4_host_...`. The simulator has them, and `f4_device.c` has them for the F4.
- `f4_link.h` and `f4.ld`: the memory that a program and the firmware share, and the places of a program in memory. `f4_link.h` is a copy of `loader/f4_link.h`: change both.
- The examples, and the workers of the compiler and the simulator.
- `vibe-rules-text`: the part of the VIBE prompt that is the same for each idea. After it, the page adds all of `f4.h`.

Each example also has a picture in the gallery: the icons and the lights of its keys. That is `LOOKS` in the script of the page, by the name of the example.

Test the examples with `node test_examples.js`.

## Programs on the F4

The page sends a program to the F4 over WebHID, so this works in Chrome and Edge on a computer. The connection is the raw HID connection that VIA uses too. The page only talks to a keypad with the USB name "Keychron F4 Studio": that is the firmware with the program loader.

- **Run on F4**: the program runs from RAM, until you stop it or unplug the F4.
- **Keep on F4**: the F4 also keeps the program in flash, and starts it when you plug it in. Hold the front right key while you plug in the F4 to skip this once.
- While a program runs, the normal key layout and lights are off. After **Stop** they are back.

| Memory | For |
|---|---|
| RAM, first 32 KB | the firmware |
| RAM, 8 KB and 56 KB after that | the stack of the program, and the program with its data |
| Flash, first 128 KB | the firmware |
| Flash, from 128 KB | the kept program |
| Flash, 2 KB from 188 KB | the numbers of `f4_save()`, written at most once in 10 seconds and when a program stops |
| Flash, last 6 KB | the settings of QMK |

A mistake in a program cannot harm the firmware. The program runs in the unprivileged mode of the chip, and the memory protection unit gives it only its own 64 KB of RAM, and the flash to read. When it breaks a rule, divides by zero, or takes longer than half a second in `setup()` or `loop()`, the firmware stops it, releases all keys, and the page tells why.

Any program on the computer that can use the raw HID connection can also send a program to the F4, in the same way as VIA can change the key layout.

The files in `loader/`:

| File | What it does |
|---|---|
| `f4_loader.c` | The commands of the page, the kept program, the numbers, and the connection with QMK. |
| `f4_sandbox.c` | Runs a function of the program without rights, and always comes back. |
| `f4_link.h` | The memory that a program and the firmware share. |
| `loader.patch` | Small changes in the firmware: 32 KB of RAM, two functions with another name, and the USB name. |
| `test_main.c` | Runs the loader in an emulator: only for `test_loader.js`. |

## Install the firmware from the page

The button **Firmware** opens a window that installs the Studio firmware on an F4, or puts back a copy of the firmware that it had. This uses WebUSB, and the bootloader that is in the chip (`2E3C:DF11`). On Windows, that bootloader needs the WinUSB driver once: see `src/f4studio/README.md`.

1. The page reads all 256 KB of the flash, and saves them as `f4-copy-….bin`. Nothing is written before that.
2. It looks for the USB ID `3434:0464` in what it read. It refuses another keyboard with the same chip. An F4 with incomplete firmware may have no ID: then the page says that it cannot see what it is.
3. It builds the firmware from `firmware/source.tar.gz`, with up to four workers, and checks its SHA-256. This takes about 15 seconds. The archive is the complete source, with the licences.
4. It writes only the sectors of 2 KB that are different, reads all 256 KB again, and compares every byte. The settings and a kept program stay.
5. It starts the firmware.

The page never uses the second part of the bootloader (the option bytes of the chip), and never erases the whole chip or unlocks it. When something goes wrong while it writes, the F4 does not start, but its bootloader still works: do the steps again.

Tested on 27 December 2026 with a simulated bootloader (unplugging at several moments, a wrong byte, another keyboard, a wrong file, no driver), and then on the real F4 in Chrome on Windows. The page put the original firmware of Keychron back, and then installed the Studio firmware on it. The copy that it made in between was identical to the original backup. Not tested: macOS, Linux, and Edge.

## Build the firmware

First run `../keychron-f4-he-8k-qmk/build.sh` (the GCC build) and `build_compiler.sh`. Then, in WSL:

```bash
./make_platform.sh site
node build_firmware.js ~/.cache/f4studio/firmware
```

This takes 20 to 30 seconds with 4 workers. These scripts do not write to the keypad.

`build_firmware.js` shows the SHA-256 of the firmware. The page only installs a firmware with the SHA-256 in `FIRMWARE` in `index.html`, so change it there, but only after a test on a real F4.

### Test the loader without the F4

`test_loader.js` needs `qemu-system-arm`. Build the loader with `loader/test_main.c` in place of the rest of the firmware, and run it:

```bash
P=~/.cache/f4studio; OS=lib/chibios/os/common
rm -rf $P/platform-test; cp -r $P/platform $P/platform-test; cp loader/*.[ch] $P/platform-test/w/loader/
printf '%s\n' $OS/startup/ARMCMx/compilers/GCC/{crt0_v7m.S,vectors.S,crt1.c} $OS/ports/ARMv7-M/compilers/GCC/chcoreasm.S $OS/ports/ARMv7-M/chcore.c loader/{f4_loader,f4_sandbox,test_main}.c > $P/platform-test/sources
node build_firmware.js $P/firmware-test 4 $P/platform-test
node test_loader.js qemu-system-arm $P/firmware-test/f4.elf
```

The test sends all examples and a program with 60,000 characters of calculations to the emulator, and compares what they do with the simulator. It also runs 26 programs with mistakes, and tests the transfer, the kept program and the numbers. The loader, the start-up code and the interrupt code are the real ones. The keys, the USB connection, the lights and the flash are not.

## Results on 27 December 2026

| | GCC 14.2 | Clang in WebAssembly | with the program loader |
|---|---|---|---|
| Firmware size | 76,196 bytes | 87,776 bytes | 93,104 bytes |
| RAM for data | 9,664 bytes | 9,204 bytes | 11,388 bytes |
| Deepest stack in an interrupt | 104 bytes | 88 bytes | 88 bytes |
| Deepest stack in the main loop | 644 bytes | 600 bytes | 600 bytes |

The stack numbers follow direct calls only, not calls through function pointers.

The build without the program loader, compared with the GCC build:

- The interrupt tables have the same handlers in the same places.
- All tables and variables with the same name start with the same data. This includes the key layout and the USB descriptions.
- 113 sizes, alignments and positions of data structures are the same, including those of the saved settings.
- There are no double-precision calculations, and nothing unlocks the option bytes of the chip.

The build without the program loader was flashed to the keypad on 27 December 2026 and read back without differences. It starts, Windows sees all its parts, the key layout and the four sensors read correctly, and all four keys and the lights work.

The build with the program loader was flashed on the same day, and read back without differences. Programs run on the real chip: 9,592 bytes arrive in about 60 ms, and ten programs with mistakes were all stopped, as in the emulator. A first build had a fault that all Clang builds before it had too (see "Good to know"): sometimes a `float` changed when an interrupt came. The build of 93,104 bytes has the correction. On the real chip, it gave the right 62,679 characters of calculations in three of three runs. All four keys, the lights, and running and keeping a program from the page work.

## Good to know

- `-fshort-enums` is necessary. GCC gives an enum the smallest type that fits, and Clang does not do that by itself. Without it, the layout of data structures is different.
- Clang starts a second program for assembly files, and a page cannot do that. `build_firmware.js` therefore does those files in two runs: first `-E`, then the assembly.
- Clang leaves out `(void) __get_FPSCR();`, because nothing uses the result. ChibiOS does that at the end of each interrupt to make the chip save its FPU registers. Without it, they come back with other values. `clang.patch` has an instruction in its place that Clang keeps. `test_loader.js` finds this fault, because most interrupts in `test_main.c` do not use the FPU.
- QMK compiles `board.c` with an option of its own (`init_hooks.h`). `make_platform.sh` copies it.
