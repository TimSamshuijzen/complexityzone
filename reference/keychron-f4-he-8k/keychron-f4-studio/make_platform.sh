#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-only
# Copyright (C) 2026 Tim Samshuijzen
#
# make_platform.sh - collects everything that the browser compiler needs to build the F4 firmware: the source files
# that the GCC build used (QMK, ChibiOS, Keychron), the headers of newlib and of Clang, two functions of
# compiler-rt, f4_libc.c, the program loader, and the compiler options. The QMK folder is only read.
#
#   make_platform.sh [OUT]      OUT is ~/.cache/f4studio/platform if it is not given
#   make_platform.sh site       also packs it for the page: src/f4studio/firmware/source.tar.gz
#
# First run ../keychron-f4-he-8k-qmk/build.sh (it leaves the lists of files and options) and build_compiler.sh.
#
# OUT gets:
#   w/        the source files, with both patches      newlib/, clang-res/   the headers
#   rt/       f4_libc.c and compiler-rt               cflags, asflags       the options for C and for assembly
#   sources   the files to compile, in the order of the link; after a file, the options for only that file
#   licences/ and README.txt
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
SITE=; if [ "${1:-}" = site ]; then SITE=$HERE/../../../src/f4studio/firmware; shift; fi
OUT=${1:-$HOME/.cache/f4studio/platform}
W=${F4_WASM:-$HOME/.cache/f4studio}
QMK=${F4_QMK:-$HOME/keychron-f4-qmk}
GCC=$QMK/tools/root/usr
BUILD=.build/obj_keychron_f4_he_8k_default
STARTUP=os/common/startup/ARMCMx/compilers/GCC
ASSEMBLY="lib/chibios/$STARTUP/crt0_v7m.S lib/chibios/$STARTUP/vectors.S lib/chibios/os/common/ports/ARMv7-M/compilers/GCC/chcoreasm.S"
LLVM=$HOME/.cache/fm1studio/wasm/llvm-project
[ -d "$LLVM" ] || LLVM=$W/llvm-project
export LD_LIBRARY_PATH=$GCC/lib/x86_64-linux-gnu

cd "$QMK/qmk_firmware"
[ -f "$BUILD/obj.txt" ] || { echo "No GCC build in $PWD/$BUILD: run build.sh first."; exit 1; }
[ ! -e "$OUT" ] || [ -f "$OUT/sources" ] || { echo "$OUT is not a folder of this script: give another one."; exit 1; }
rm -rf "$OUT"; mkdir -p "$OUT/w" "$OUT/rt/builtins/arm"

one_per_line() { tr ' \\' '\n\n' | sed 's/:$//'; }    # the file names in a list of dependencies

# The files: what GCC read for each C file, what it reads for the assembly files, and the linker scripts.
{
  find "$BUILD" -name '*.d' -print0 | xargs -0 cat | one_per_line
  for file in $ASSEMBLY; do
    echo "$file"
    PATH=$GCC/bin:$PATH arm-none-eabi-gcc -M $(sed 's/-Wa,[^ ]*//g' "$BUILD/asflags.txt") "$file" | one_per_line
  done
  ls lib/chibios/$STARTUP/ld/rules*.ld lib/chibios-contrib/$STARTUP/ld/AT32F405xB.ld
} | grep -v '^/' | grep -E '\.(c|h|inc|def|S|ld)$' \
  | python3 -c 'import os.path, sys; print("\n".join(sorted({os.path.normpath(line.strip()) for line in sys.stdin})))' > "$OUT/files"
tar cf - -T "$OUT/files" | tar xf - -C "$OUT/w"
patch -s -p1 -d "$OUT/w" < "$HERE/clang.patch"
patch -s -p1 -d "$OUT/w" < "$HERE/loader/loader.patch"
mkdir "$OUT/w/loader"; cp "$HERE"/loader/*.[ch] "$OUT/w/loader/"

cp -r "$GCC/include/newlib" "$OUT/newlib"; rm -rf "$OUT/newlib/c++"
mkdir -p "$OUT/clang-res/include"
cp "$W"/build/lib/clang/23/include/{__float_*,__stdarg_*,__stddef_*,float,limits,stdarg,stdbool,stddef,stdint}.h "$OUT/clang-res/include/"
B=$LLVM/compiler-rt/lib/builtins
cp "$B"/*.h "$B"/*.inc "$B/udivmoddi4.c" "$OUT/rt/builtins/"
cp "$B/arm/aeabi_uldivmod.S" "$OUT/rt/builtins/arm/"
cp "$HERE/f4_libc.c" "$OUT/rt/"

# The options of GCC, except for the ones that Clang does not have or names differently.
tr '\n' ' ' < "$BUILD/cflags.txt" | sed -E 's/-Werror( |$)/ /; s/-mno-thumb-interwork//; s/-fsingle-precision-constant/-Xclang -cl-single-precision-constant/' > "$OUT/cflags"
tr '\n' ' ' < "$BUILD/asflags.txt" > "$OUT/asflags"

# QMK gives one file (board.c) an option of its own: init_hooks.h renames its start-up functions.
for object in $(cat "$BUILD/obj.txt"); do
  list=${object%.o}.d
  if [ -f "$list" ]; then
    file=$(one_per_line < "$list" | awk '/\.c$/ && !found++')
    if grep -q init_hooks.h "$list"; then file="$file -include tmk_core/protocol/chibios/init_hooks.h"; fi
    echo "$file"
  else
    for file in $ASSEMBLY; do if [ "$(basename "$file" .S)" = "$(basename "$object" .o)" ]; then echo "$file"; fi; done
  fi
done > "$OUT/sources"
printf 'loader/f4_loader.c\nloader/f4_sandbox.c\n' >> "$OUT/sources"

mkdir "$OUT/licences"
cp LICENSE "$OUT/licences/GPL-2.0.txt"
cp lib/chibios/license.txt "$OUT/licences/GPL-3.0.txt"
cp lib/printf/LICENSE "$OUT/licences/printf.txt"
cp "$LLVM/LICENSE.TXT" "$OUT/licences/Apache-2.0-and-LLVM.txt"
cp "$GCC/share/doc/libnewlib-arm-none-eabi/copyright" "$OUT/licences/newlib.txt"
cp "$HERE/source-readme.txt" "$OUT/README.txt"
echo "$(wc -l < "$OUT/files") files, $(wc -l < "$OUT/sources") to compile: $OUT"

# The same files give the same archive: sorted, and without dates and owners.
if [ -n "$SITE" ]; then
  mkdir -p "$SITE"
  tar cf - -C "$OUT" --format=ustar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --mode=u=rwX,go=rX \
    README.txt asflags cflags clang-res licences newlib rt sources w | gzip -9n > "$SITE/source.tar.gz"
  echo "$(stat -c %s "$SITE/source.tar.gz") bytes: src/f4studio/firmware/source.tar.gz"
fi
