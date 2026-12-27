// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
#pragma once

#include <stdint.h>

typedef enum { F4_RETURNED, F4_CRASHED, F4_HANGS } f4_result_t;

// Why the last program crashed, as the chip tells it (CFSR), and the address that it used.
extern uint32_t f4_crash_cause, f4_crash_address;

// Runs a function of the program, with the program's own stack and without any rights outside F4_MEMORY.
// It always comes back: a function that crashes, or that runs longer than half a second, is stopped.
f4_result_t f4_sandbox_run(void (*function)(void));
