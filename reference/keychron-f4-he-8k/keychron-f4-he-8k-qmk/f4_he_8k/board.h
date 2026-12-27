// SPDX-License-Identifier: GPL-2.0-or-later
#pragma once

#include_next <board.h>

/* The F4 has the 256 KB chip. The generic board is the 128 KB one, which has smaller flash pages. */
#undef AT32F405KB
#define AT32F405RC
