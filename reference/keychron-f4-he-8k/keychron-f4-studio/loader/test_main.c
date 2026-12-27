// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// test_main.c - runs the program loader in an emulator (QEMU), without the rest of the firmware. The loader, the start-up
// code and the interrupt code of ChibiOS are the real ones. The keys, the USB connection and the flash are not.
//
// test_loader.js sends commands to the standard input, and gets lines of text back:
//   H and 32 bytes   a message from the page             T and 4 bytes   how deep the keys are
//   M and 2 bytes    that many milliseconds go by        P               unplugs the F4 and plugs it in again
//   L                the lights                          K               does the normal key layout work?

#include QMK_KEYBOARD_H
#include "f4_link.h"
#include "usb_main.h"
#include "via.h"

// ---- Input and output, through the emulator ----

static int semihost(int operation, const void *argument) {
    register int         r0 __asm("r0") = operation;
    register const void *r1 __asm("r1") = argument;
    __asm volatile("bkpt 0xAB" : "+r"(r0) : "r"(r1) : "memory");
    return r0;
}

static void get(void *to, uint32_t size) {
    static int input = -1;
    if (input < 0) input = semihost(1, (const uint32_t[]){(uint32_t) ":tt", 0, 3});
    while (size) {
        uint32_t missing = semihost(6, (const uint32_t[]){input, (uint32_t)to, size});
        if (missing == size) semihost(0x18, (const void *)0x20026);  // the end of the input
        to = (char *)to + size - missing;
        size = missing;
    }
}

static void put(const char *name, const void *data, uint32_t size) {
    static char line[100];
    char       *end = line;
    while (*name) *end++ = *name++;
    for (const uint8_t *byte = data; size--; byte++) {
        *end++ = "0123456789abcdef"[*byte >> 4];
        *end++ = "0123456789abcdef"[*byte & 15];
    }
    *end++ = '\n';
    *end   = 0;
    semihost(4, line);
}

// ---- Timers and interrupts: 10 times in each millisecond, one at the priority of the real timer and two others ----

static uint32_t         ticks;
static virtual_timer_t *timer_set;
static vtfunc_t         timer_function;
static uint32_t         timer_end;
volatile uint32_t       interrupts;

void chVTDoSetI(virtual_timer_t *timer, sysinterval_t delay, vtfunc_t function, void *parameter) {
    timer->dlist.next = (ch_delta_list_t *)timer;  // "armed", for chVTIsArmedI()
    timer_set         = timer;
    timer_function    = function;
    timer_end         = ticks + delay / 100;
}
void chVTDoResetI(virtual_timer_t *timer) {
    timer->dlist.next = NULL;
    timer_set         = NULL;
}
bool chSchIsPreemptionRequired(void) { return false; }  // the F4 has one thread, and the idle thread
void chSchDoPreemption(void) { put("BAD preemption", NULL, 0); }
void chThdExit(msg_t message) {}

CH_IRQ_HANDLER(SysTick_Handler) {
    CH_IRQ_PROLOGUE();
    static uint32_t part;
    if (++part % 10 == 0) ticks++;
    NVIC_SetPendingIRQ(1);
    if (timer_set && ticks >= timer_end) {
        virtual_timer_t *timer = timer_set;
        chVTDoResetI(timer);
        timer_function(timer, NULL);
    }
    CH_IRQ_EPILOGUE();
}

CH_IRQ_HANDLER(Vector40) {  // interrupt 0
    CH_IRQ_PROLOGUE();
    interrupts++;
    for (volatile int wait = 0; wait < 30; wait++) {}
    CH_IRQ_EPILOGUE();
}

CH_IRQ_HANDLER(Vector44) {  // interrupt 1, with a higher priority: it comes in the middle of interrupt 0
    CH_IRQ_PROLOGUE();
    static uint32_t count;
    if (++count % 3) NVIC_SetPendingIRQ(0);
    // Some interrupts use the FPU, and most do not: the FPU registers of the program must stay the same in both cases.
    if (count % 4 == 0) {
        volatile float work = count;
        work = work * 1.5f + 1;
    }
    CH_IRQ_EPILOGUE();
}

// ---- The hardware that is not there ----

uint8_t  travels[4];
uint32_t now;
static bool lights_on, flash_open;

EFlashDriver EFLD1;
static const flash_descriptor_t descriptor = {.address = (uint8_t *)0x0FFE0000, .size = 256 * 1024};  // KEPT is at 0x10000000, in RAM
static const flash_descriptor_t *get_descriptor(void *instance) { return &descriptor; }
static bool is_outside(uint32_t offset, uint32_t size) {
    if (flash_open && offset >= 0x20000 && offset + size <= 0x2F800) return false;
    put("BAD flash ", (const uint32_t[]){offset, size}, 8);
    return true;
}
static flash_error_t flash_program(void *instance, flash_offset_t offset, size_t size, const uint8_t *data) {
    if (is_outside(offset, size)) return FLASH_ERROR_PROGRAM;
    for (uint32_t i = 0; i < size; i++) {
        uint8_t *place = descriptor.address + offset + i;
        if (*place != 0xFF) { put("BAD not erased ", &offset, 4); return FLASH_ERROR_PROGRAM; }
        *place = data[i];
    }
    return FLASH_NO_ERROR;
}
static flash_error_t flash_erase(void *instance, flash_sector_t sector) {
    if (is_outside(sector * 2048, 2048)) return FLASH_ERROR_ERASE;
    memset(descriptor.address + sector * 2048, 0xFF, 2048);
    put("erase ", &sector, 2);
    return FLASH_NO_ERROR;
}
static flash_error_t flash_query(void *instance, uint32_t *wait) { return FLASH_NO_ERROR; }
static const struct EFlashDriverVMT methods = {.get_descriptor = get_descriptor, .program = flash_program, .start_erase_sector = flash_erase, .query_erase = flash_query};
flash_error_t flashWaitErase(BaseFlash *flash) { return FLASH_NO_ERROR; }
msg_t eflStart(EFlashDriver *driver, const EFlashConfig *config) { flash_open = true; return HAL_RET_SUCCESS; }
void  eflStop(EFlashDriver *driver) { flash_open = false; }

uint8_t  analog_matrix_get_travel(uint8_t row, uint8_t col) { return travels[row * 2 + col]; }
uint32_t timer_read32(void) { return now; }
uint32_t timer_elapsed32(uint32_t last) { return now - last; }
uint8_t  rgb_matrix_is_enabled(void) { return lights_on; }
void     rgb_matrix_enable_noeeprom(void) { lights_on = true; }
void     rgb_matrix_disable_noeeprom(void) { lights_on = false; }
void     rgb_matrix_set_color(int index, uint8_t red, uint8_t green, uint8_t blue) { put("light ", (const uint8_t[]){index, red, green, blue}, 4); }
void     clear_keyboard(void) { put("clear", NULL, 0); }
void     host_keyboard_send(report_keyboard_t *report) { put("keys ", (const uint8_t[]){report->mods, report->keys[0], report->keys[1], report->keys[2], report->keys[3], report->keys[4], report->keys[5]}, 7); }
void     host_consumer_send(uint16_t usage) { put("media ", &usage, 2); }
void     host_mouse_send(report_mouse_t *report) { put("mouse ", (const uint8_t[]){report->buttons, report->x, report->y, report->v}, 4); }
void     raw_hid_send(uint8_t *data, uint8_t length) { put("answer ", data, length); }
bool     keychron_via_command_kb(uint8_t src, uint8_t *data, uint8_t length) { put("via ", data, length); return true; }
USBDriver USBD2;
void __early_init(void) {}
void __late_init(void) {}

// ---- The test ----

// The registers that a function must give back, and the FPU registers too. Each call of the loader is checked.
extern bool check_registers(void (*function)(void));
__asm(".text\n.thumb\n.thumb_func\n.global check_registers\ncheck_registers:\n"
      "push {r4-r11, lr}\n vpush {s16-s31}\n sub sp, #4\n"
      "movw r4, #0x1234\n mov r5, r4\n mov r6, r4\n mov r7, r4\n mov r8, r4\n mov r9, r4\n mov r10, r4\n mov r11, r4\n"
      "vmov s16, r4\n vmov s23, r4\n vmov s31, r4\n"
      "blx r0\n"
      "movw r0, #0x1234\n eor r4, r0\n eor r5, r0\n eor r6, r0\n eor r7, r0\n eor r8, r0\n eor r9, r0\n eor r10, r0\n eor r11, r0\n"
      "orr r4, r5\n orr r4, r6\n orr r4, r7\n orr r4, r8\n orr r4, r9\n orr r4, r10\n orr r4, r11\n"
      "vmov r1, s16\n eor r1, r0\n orr r4, r1\n vmov r1, s23\n eor r1, r0\n orr r4, r1\n vmov r1, s31\n eor r1, r0\n orr r4, r1\n"
      "cmp r4, #0\n ite eq\n moveq r0, #1\n movne r0, #0\n"
      "add sp, #4\n vpop {s16-s31}\n pop {r4-r11, pc}\n");

void housekeeping_task_user(void);
bool rgb_matrix_indicators_user(void);
bool pre_process_record_user(uint16_t keycode, keyrecord_t *record);
bool via_command_kb(uint8_t src, uint8_t *data, uint8_t length);

static uint8_t message[32];
static void receive(void) { via_command_kb(0, message, 32); }

static void check(void) {  // after each command
    uint32_t control = __get_CONTROL(), stack = __get_PSP();
    if ((control & 3) != 2 || __get_BASEPRI() || SCB->CCR & SCB_CCR_DIV_0_TRP_Msk || stack < 0x20000400 || stack > 0x20002400)
        put("BAD state ", (const uint32_t[]){control, stack, __get_BASEPRI()}, 12);
    // Below the memory of the program, a guard of 200 bytes is for the interrupt code.
    for (const uint32_t *place = (const uint32_t *)0x20007000; place < (const uint32_t *)(F4_MEMORY - 200); place++)
        if (*place != 0xABCDABCD) { put("BAD memory ", &place, 4); break; }
    for (const uint32_t *place = (const uint32_t *)(F4_MEMORY + F4_MEMORY_SIZE); place < (const uint32_t *)0x20019800; place++)
        if (*place != 0xABCDABCD) { put("BAD memory ", &place, 4); break; }
}

int main(void) {
    port_init(NULL);
    port_enable();
    EFLD1.vmt = &methods;
    USBD2.state = USB_ACTIVE;
    if (*(volatile uint32_t *)0x1000FFF0 != 0xF4F4F4F4) memset((void *)0x10000000, 0x5A, 0xF800);  // the flash starts with something else in it
    *(volatile uint32_t *)0x1000FFF0 = 0xF4F4F4F4;                                                  // but not after a P
    for (uint32_t *place = (uint32_t *)0x20007000; place < (uint32_t *)F4_MEMORY; place++) *place = 0xABCDABCD;
    for (uint32_t *place = (uint32_t *)(F4_MEMORY + F4_MEMORY_SIZE); place < (uint32_t *)0x20019800; place++) *place = 0xABCDABCD;
    NVIC_SetPriority(SysTick_IRQn, 8);
    NVIC_SetPriority(0, 14);
    NVIC_SetPriority(1, 6);
    NVIC_EnableIRQ(0);
    NVIC_EnableIRQ(1);
    SysTick->LOAD = 16800 - 1;
    SysTick->CTRL = SysTick_CTRL_CLKSOURCE_Msk | SysTick_CTRL_TICKINT_Msk | SysTick_CTRL_ENABLE_Msk;
    put("ready", NULL, 0);
    while (true) {
        uint8_t command;
        get(&command, 1);
        switch (command) {
            case 'H':
                get(message, 32);
                if (!check_registers(receive)) put("BAD registers", NULL, 0);
                break;
            case 'T': get(travels, 4); break;
            case 'L': rgb_matrix_indicators_user(); break;
            case 'K': put("normal keys ", (const uint8_t[]){pre_process_record_user(0, NULL)}, 1); break;
            case 'I': put("interrupts ", (const void *)&interrupts, 4); break;
            case 'P': NVIC_SystemReset();
            case 'M': {
                uint16_t ms;
                get(&ms, 2);
                while (ms--) {
                    now++;
                    NVIC_SetPendingIRQ(0);
                    NVIC_SetPendingIRQ(1);
                    if (!check_registers(housekeeping_task_user)) put("BAD registers", NULL, 0);
                }
                break;
            }
        }
        check();
        put("done", NULL, 0);
    }
}
