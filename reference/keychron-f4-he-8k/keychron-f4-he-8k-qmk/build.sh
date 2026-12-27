#!/bin/bash
# Builds the F4 firmware in WSL. It does not touch the keypad.
# Needs ~/keychron-f4-qmk with two folders:
#   qmk_firmware  Keychron's QMK, branch 2025q3, commit 57e682caa0a821e6de1b589e6f983f266151ab02
#   tools         the ARM compiler and the qmk Python packages
set -e
here=$(cd "$(dirname "$0")" && pwd)
base=~/keychron-f4-qmk
export PATH="$base/tools/root/usr/bin:$base/tools/py/bin:$PATH" PYTHONPATH="$base/tools/py"

cd "$base/qmk_firmware"
git checkout -q -- keyboards/keychron/common
git apply "$here/keychron-shared-code.patch"
rm -rf keyboards/keychron/f4_he_8k
cp -rp "$here/f4_he_8k" keyboards/keychron/

# DFU_SUFFIX_ARGS is empty because the label it adds to the file is optional and needs another tool.
make -j"$(nproc)" SKIP_GIT=yes DFU_SUFFIX_ARGS= keychron/f4_he_8k:default
cp keychron_f4_he_8k_default.bin "$here/f4-he-8k-qmk.bin"
