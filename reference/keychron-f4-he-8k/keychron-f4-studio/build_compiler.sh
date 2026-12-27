#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-only
# Copyright (C) 2026 Tim Samshuijzen
#
# build_compiler.sh - clang, ld.lld and wasm-ld as WebAssembly, with two targets: WebAssembly (the
# simulator of Keychron F4 Studio) and ARM (the chip of the F4). Made after build_compiler.sh of FM-1 Studio.
#
#   build_compiler.sh        builds the compiler in ~/.cache/f4studio (F4_WASM gives another place)
#   build_compiler.sh site   puts the built compiler, compressed, in src/keychron-f4-he-8k/compiler
#
# It runs on Linux x86-64 (on Windows: in WSL) and needs git, python3, g++, cmake and ninja.
# If FM-1 Studio's compiler was built on this computer (~/.cache/fm1studio/wasm), its LLVM source,
# Emscripten and tablegen tools are used, and nothing is downloaded. That folder is only read.
set -euo pipefail

LLVM_URL=https://github.com/jvitkauskas/pi32v2-llvm.git   # LLVM 23.1.5; its extra target pi32v2 is not built
LLVM_REV=60b0340f47083cf088903030a9b55d8a65525dde
EMSDK_URL=https://github.com/emscripten-core/emsdk.git
EMSDK_VERSION=7.0.0
TARGETS="WebAssembly;ARM"
JOBS=${JOBS:-6}                # a compile job of clang's larger files takes about 1 GB of memory
export GIT_TERMINAL_PROMPT=0

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
W=${F4_WASM:-$HOME/.cache/f4studio}
FM1=$HOME/.cache/fm1studio/wasm

die() { echo "build_compiler: $*" >&2; exit 1; }
step() { printf '\n== %s %s\n' "$(date +%H:%M:%S)" "$*"; }

# ---- To the site ----

if [ "${1:-}" = site ]; then
    SITE=$(cd "$HERE/../../.." && pwd)/src/keychron-f4-he-8k/compiler
    [ -f "$W/out/llvm.wasm" ] || die "no compiler in $W/out: run build_compiler.sh first"
    mkdir -p "$SITE/licences"
    gzip -9 -n -c "$W/out/llvm.wasm" > "$SITE/llvm.wasm.gz"
    cp "$W/out/llvm.js" "$SITE/"
    cp "$W/licences/"* "$SITE/licences/"
    ls -l "$SITE"
    exit 0
fi

for tool in git python3 g++ cmake ninja; do
    command -v "$tool" > /dev/null || die "this computer does not have $tool"
done
mkdir -p "$W"

# ---- 1. The source of LLVM ----

L=$W/llvm-project
[ "$(git -C "$FM1/llvm-project" rev-parse HEAD 2> /dev/null || true)" = "$LLVM_REV" ] && L=$FM1/llvm-project
if [ "$(git -C "$L" rev-parse HEAD 2> /dev/null || true)" != "$LLVM_REV" ]; then
    step "1. LLVM ${LLVM_REV:0:7} (a download of some hundred MB)"
    mkdir -p "$L"
    [ -d "$L/.git" ] || git -C "$L" init -q
    git -C "$L" fetch -q --depth 1 "$LLVM_URL" "$LLVM_REV"
    git -C "$L" -c advice.detachedHead=false checkout -q FETCH_HEAD
fi
echo "LLVM source: $L"

# ---- 2. Emscripten ----

EMSDK=$W/emsdk
[ -x "$FM1/emsdk/upstream/emscripten/emcc" ] && EMSDK=$FM1/emsdk
if [ ! -x "$EMSDK/upstream/emscripten/emcc" ]; then
    step "2. Emscripten $EMSDK_VERSION"
    [ -d "$EMSDK/.git" ] || git clone -q --depth 1 "$EMSDK_URL" "$EMSDK"
    (cd "$EMSDK" && ./emsdk install "$EMSDK_VERSION" && ./emsdk activate "$EMSDK_VERSION") > "$W/emsdk-install.log" 2>&1 ||
        { tail -20 "$W/emsdk-install.log"; die "Emscripten did not install"; }
fi
# Emscripten writes to its cache: use a copy in our own folder.
[ -d "$W/emcache" ] || cp -r "$EMSDK/upstream/emscripten/cache" "$W/emcache"
# shellcheck disable=SC1091
. "$EMSDK/emsdk_env.sh" > /dev/null 2>&1
export EM_CACHE=$W/emcache
emcc --version | head -1

# ---- 3. tablegen for this computer ----

NATIVE=$W/native
[ "$L" = "$FM1/llvm-project" ] && [ -x "$FM1/native/bin/clang-tblgen" ] && [ -x "$FM1/native/bin/llvm-tblgen" ] && NATIVE=$FM1/native
if [ ! -x "$NATIVE/bin/clang-tblgen" ] || [ ! -x "$NATIVE/bin/llvm-tblgen" ]; then
    step "3. LLVM's tablegen tools for this computer"
    cmake -G Ninja -S "$L/llvm" -B "$NATIVE" -DCMAKE_BUILD_TYPE=Release \
        -DLLVM_ENABLE_PROJECTS=clang -DLLVM_TARGETS_TO_BUILD="$TARGETS" \
        -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_EXAMPLES=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF \
        -DLLVM_ENABLE_ZLIB=OFF -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_LIBXML2=OFF > "$W/native.log" 2>&1 &&
        ninja -C "$NATIVE" -j "$JOBS" llvm-min-tblgen llvm-tblgen clang-tblgen >> "$W/native.log" 2>&1 ||
        { tail -40 "$W/native.log"; die "the tablegen build failed"; }
fi

# ---- 4. clang and lld with Emscripten ----

if [ ! -f "$W/build/build.ninja" ] || ! grep -qx "LLVM_TARGETS_TO_BUILD:STRING=$TARGETS" "$W/build/CMakeCache.txt"; then
    step "4. Configuration for Emscripten"
    # The multicall tool takes each tool that can go into it: all but clang and lld are switched off.
    off=()
    for d in $(cd "$L" && grep -rl GENERATE_DRIVER llvm/tools --include=CMakeLists.txt | xargs -n1 dirname | xargs -n1 basename); do
        off+=("-DLLVM_TOOL_$(echo "$d" | tr 'a-z-' 'A-Z_')_BUILD=OFF")
    done
    off+=(-DCLANG_TOOL_CLANG_SCAN_DEPS_BUILD=OFF -DCLANG_TOOL_CLANG_INSTALLAPI_BUILD=OFF)
    emcmake cmake -G Ninja -S "$L/llvm" -B "$W/build" \
        -DCMAKE_BUILD_TYPE=MinSizeRel \
        -DLLVM_HOST_TRIPLE=wasm32-unknown-emscripten \
        -DLLVM_TARGETS_TO_BUILD="$TARGETS" -DLLVM_DEFAULT_TARGET_TRIPLE=thumbv7em-none-eabihf \
        -DLLVM_ENABLE_PROJECTS="clang;lld" \
        -DLLVM_TOOL_LLVM_DRIVER_BUILD=ON "${off[@]}" \
        -DLLVM_NATIVE_TOOL_DIR="$NATIVE/bin" \
        -DLLVM_ENABLE_THREADS=OFF -DLLVM_ENABLE_PIC=OFF -DLLVM_ENABLE_PLUGINS=OFF \
        -DLLVM_ENABLE_ZLIB=OFF -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_LIBXML2=OFF -DLLVM_ENABLE_LIBEDIT=OFF \
        -DLLVM_ENABLE_LIBPFM=OFF \
        -DCLANG_PLUGIN_SUPPORT=OFF -DCLANG_ENABLE_STATIC_ANALYZER=OFF -DCLANG_ENABLE_ARCMT=OFF \
        -DCLANG_ENABLE_BOOTSTRAP=OFF \
        -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_EXAMPLES=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF -DLLVM_INCLUDE_DOCS=OFF \
        -DCLANG_INCLUDE_TESTS=OFF -DCLANG_INCLUDE_DOCS=OFF \
        -DLLVM_PARALLEL_LINK_JOBS=1 \
        -DCMAKE_CXX_FLAGS="-Dwait4=__syscall_wait4" \
        -DCMAKE_EXE_LINKER_FLAGS="-sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=8MB" > "$W/configure.log" 2>&1 ||
        { tail -40 "$W/configure.log"; rm -f "$W/build/build.ninja"; die "the configuration for Emscripten failed"; }
fi
step "4. The build: $(ninja -C "$W/build" -n llvm-driver clang-resource-headers | grep -c '^\[' || true) steps with $JOBS jobs"
if ! ninja -C "$W/build" -j "$JOBS" llvm-driver clang-resource-headers > "$W/build.log" 2>&1; then
    grep -n -m3 -B2 -A30 'FAILED:' "$W/build.log" | cut -c1-1500 | head -90
    die "the build stopped (all of its text: $W/build.log)"
fi

# ---- 5. The two programs ----

# The link command of the build, with other settings and another output file.
variant() {   # variant OUTPUT.js SETTING...
    local out=$1 link
    shift
    link=$(cd "$W/build" && ninja -t commands llvm-driver | grep -E -- '-o bin/llvm(\.js)? ' | tail -1 | sed 's/ && /\n/g' | grep 'em++')
    [ -n "$link" ] || die "the build has no link command for llvm"
    link=$(echo "$link" | sed -E "s# -o bin/llvm(\.js)? # -o $out #")
    (cd "$W/build" && bash -c "$link -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=8MB -sEXIT_RUNTIME=1 $*")
}
mkdir -p "$W/out" "$W/licences"
if [ ! -f "$W/out/llvm.wasm" ] || [ "$W/build/bin/llvm.wasm" -nt "$W/out/llvm.wasm" ]; then
    step "5. Link for Node (the real file system) and for the browser (a file system in memory)"
    variant "$W/out/llvm-node.js" -sNODERAWFS=1 -sENVIRONMENT=node
    variant "$W/out/llvm.js" -sMODULARIZE=1 -sEXPORT_NAME=createLLVM -sEXPORTED_RUNTIME_METHODS=FS,callMain \
        -sINVOKE_RUN=0 -sENVIRONMENT=web,worker,node -sFORCE_FILESYSTEM=1
fi
cp "$L/LICENSE.TXT" "$W/licences/LLVM-LICENSE.TXT"
cp "$EMSDK/upstream/emscripten/LICENSE" "$W/licences/Emscripten-LICENSE.txt"
cp "$EMSDK/upstream/emscripten/system/lib/libc/musl/COPYRIGHT" "$W/licences/musl-COPYRIGHT.txt"

step "Ready: $W/out"
node "$W/out/llvm-node.js" clang --version | head -2
node "$W/out/llvm-node.js" clang -print-targets
ls -l "$W/out"
