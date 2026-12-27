The source of the Keychron F4 Studio firmware
=============================================

This is the complete source of the firmware that https://complexity.zone/f4studio/ builds and installs on a
Keychron F4 HE 8K, a keypad with four magnetic keys. The page compiles these files itself: see buildFirmware() and
compiler-worker.js in the source of the page.

  w/             QMK, in the version of Keychron (https://github.com/Keychron/qmk_firmware), with ChibiOS and
                 other libraries. Only the files that this firmware needs.
  w/keyboards/keychron/f4_he_8k/   the code for the F4
  w/loader/      the program loader
  newlib/        headers of the C library newlib
  clang-res/     headers of Clang
  rt/            f4_libc.c, and some files of LLVM's compiler-rt
  cflags         the options of Clang for the C files, which are compiled in the folder w
  asflags        the options for the assembly files (.S)
  sources        the files to compile. After a file: the options that are only for that file

New in December 2026, by Tim Samshuijzen: w/keyboards/keychron/f4_he_8k/, w/loader/ and rt/f4_libc.c.

Changed in December 2026, by Tim Samshuijzen, for the F4 and for Clang (all in w/):

  .build/obj_keychron_f4_he_8k_default/src/info_config.h
  keyboards/keychron/common/keychron_raw_hid.c
  keyboards/keychron/common/analog_matrix/analog_matrix.c, analog_matrix.h, analog_matrix_eeconfig.h
  lib/chibios/os/common/ports/ARMv7-M/chcore.c
  lib/chibios/os/common/startup/ARMCMx/compilers/GCC/ld/rules_code.ld
  lib/chibios-contrib/os/common/startup/ARMCMx/compilers/GCC/ld/AT32F405xB.ld
  lib/lib8tion/trig8.h
  tmk_core/protocol/chibios/usb_driver.h, usb_report_handling.h

This firmware is not made by Keychron. It is free software, and comes without any warranty. The firmware as a whole
has the GNU General Public License, version 3. The files have the licences that they name: the texts are in licences/.
