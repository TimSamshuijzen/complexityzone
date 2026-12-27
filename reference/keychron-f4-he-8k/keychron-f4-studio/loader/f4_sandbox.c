// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// f4_sandbox.c - runs a program that came from outside, so that its mistakes cannot harm the firmware.
//
// The program runs in the unprivileged mode of the processor. The memory protection unit (MPU) gives that mode its own
// 64 KB of RAM, and the flash to read. The rest of the RAM, the flash controller and all other hardware are closed.
// There are three ways out of the program, and all of them end in leave():
//   - the function returns: to program_end, which does "svc 1"
//   - it breaks a rule: the processor calls HardFault_Handler
//   - it takes too long: a timer lets it continue at program_end
//
// ChibiOS uses "svc 0" at the end of an interrupt. loader.patch gives its handler the name chibios_svc_handler.

#include "f4_sandbox.h"
#include "f4_link.h"
#include <ch.h>
#include <hal.h>
#include <stdbool.h>

#define TIME_LIMIT 500  // ms
#define BACK_TO_THREAD 0xFFFFFFFD  // the "return address" of a handler: to the thread, with a frame without FPU registers

uint32_t f4_crash_cause, f4_crash_address;

static volatile bool inside;                 // the program runs now
static uint32_t *volatile firmware_stack;    // where the firmware continues after it
static volatile f4_result_t result;

extern const char program_end[], program_left[];   // places in enter()
void chibios_svc_handler(void);
void _unhandled_exception(void);

#define ADDRESS_OF(register, name) "movw " register ", #:lower16:" name "\n movt " register ", #:upper16:" name "\n"

// Keeps the registers of the firmware on its own stack, and jumps into the program without rights.
__attribute__((naked, noinline)) static void enter(void (*function)(void), uint32_t program_stack) {
    __asm volatile(
        "push   {r3-r11, lr}\n"         // r3 only keeps the stack aligned to 8 bytes
        "vpush  {s16-s31}\n"
        ADDRESS_OF("r2", "firmware_stack")
        "str    sp, [r2]\n"
        ADDRESS_OF("r2", "inside")
        "movs   r3, #1\n"
        "strb   r3, [r2]\n"
        "mov    sp, r1\n"
        ADDRESS_OF("r2", "program_end")
        "orr    lr, r2, #1\n"
        "mrs    r3, control\n"
        "orr    r3, r3, #1\n"           // from here without rights
        "msr    control, r3\n"
        "isb\n"
        "bx     r0\n"
        ".global program_end, program_left\n"
        "program_end:\n"
        "svc    #1\n"
        "b      program_end\n"
        "program_left:\n"               // leave() continues here, with the rights and the stack of the firmware
        "movs   r3, #0\n"
        "vmsr   fpscr, r3\n"
        "vpop   {s16-s31}\n"
        "pop    {r3-r11, pc}\n");
}

// Called by a handler: when that handler returns, the firmware continues at program_left.
static uint32_t leave(void) {
    uint32_t *frame = firmware_stack - 8;    // what a handler takes from the stack: r0-r3, r12, lr, pc, xpsr
    for (int i = 0; i < 6; i++) frame[i] = 0;
    frame[6] = (uint32_t)program_left & ~1U;
    frame[7] = 0x01000000;
    FPU->FPCCR &= ~FPU_FPCCR_LSPACT_Msk;     // the FPU registers of the program are not needed any more
    __set_CONTROL(__get_CONTROL() & ~1U);
    __set_PSP((uint32_t)frame);
    __set_BASEPRI(0);                        // an interrupt can have been on its way out
    SCB->CCR &= ~SCB_CCR_DIV_0_TRP_Msk;
    inside = false;
    return BACK_TO_THREAD;
}

// These give the "return address" for the handler, or 0: not from the program.
__attribute__((used)) static uint32_t end_of_program(void) {
    const uint32_t *frame = (const uint32_t *)__get_PSP();
    return inside && frame[6] == ((uint32_t)program_end & ~1U) + 2 ? leave() : 0;
}

__attribute__((used)) static uint32_t crash_of_program(uint32_t return_address) {
    if (!inside || (return_address & 0xF) != 0xD) return 0;  // 0xD: from the thread, not from an interrupt
    if (result == F4_RETURNED) result = F4_CRASHED;
    f4_crash_cause   = SCB->CFSR;
    f4_crash_address = f4_crash_cause & SCB_CFSR_MMARVALID_Msk ? SCB->MMFAR : f4_crash_cause & SCB_CFSR_BFARVALID_Msk ? SCB->BFAR : 0;
    SCB->CFSR = SCB->CFSR;                   // writing a 1 clears it
    SCB->HFSR = SCB->HFSR;
    return leave();
}

__attribute__((naked)) void SVC_Handler(void) {
    __asm volatile(
        "push   {r4, lr}\n"
        "bl     end_of_program\n"
        "pop    {r4, lr}\n"
        "cbz    r0, 1f\n"
        "bx     r0\n"
        "1: b   chibios_svc_handler\n");
}

__attribute__((naked)) void HardFault_Handler(void) {
    __asm volatile(
        "mov    r0, lr\n"
        "push   {r4, lr}\n"
        "bl     crash_of_program\n"
        "pop    {r4, lr}\n"
        "cbz    r0, 1f\n"
        "bx     r0\n"
        "1: b   _unhandled_exception\n");
}

static void too_long(virtual_timer_t *timer, void *parameter) {
    (void)timer;
    (void)parameter;
    if (!inside) return;
    uint32_t *frame = (uint32_t *)__get_PSP();  // where the program was, when the timer interrupted it
    frame[6] = (uint32_t)program_end & ~1U;
    frame[7] = 0x01000000;
    result = F4_HANGS;
}

static void open_memory(uint32_t region, uint32_t address, uint32_t size, uint32_t rights) {
    MPU->RNR  = region;
    MPU->RBAR = address;
    MPU->RASR = rights << MPU_RASR_AP_Pos | MPU_RASR_C_Msk | (31 - __CLZ(size) - 1) << MPU_RASR_SIZE_Pos | MPU_RASR_ENABLE_Msk;
}

static void set_up_protection(void) {
    enum { READ = 2, READ_AND_WRITE = 3 };   // for the program. The firmware can always do both
    open_memory(0, FLASH_BASE, 256 * 1024, READ);
    open_memory(1, F4_MEMORY, F4_MEMORY_SIZE / 2, READ_AND_WRITE);
    open_memory(2, F4_MEMORY + F4_MEMORY_SIZE / 2, F4_MEMORY_SIZE / 2, READ_AND_WRITE);
    __DSB();
    MPU->CTRL = MPU_CTRL_PRIVDEFENA_Msk | MPU_CTRL_ENABLE_Msk;
    __DSB();
    __ISB();
}

f4_result_t f4_sandbox_run(void (*function)(void)) {
    static virtual_timer_t timer;
    if (!(MPU->CTRL & MPU_CTRL_ENABLE_Msk)) set_up_protection();
    result = F4_RETURNED;
    SCB->CCR |= SCB_CCR_DIV_0_TRP_Msk;       // division by zero stops the program, as in the simulator
    chVTSet(&timer, TIME_MS2I(TIME_LIMIT), too_long, NULL);
    enter(function, F4_PROGRAM);
    chVTReset(&timer);
    return result;
}
