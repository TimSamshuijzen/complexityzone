// SPDX-License-Identifier: GPL-2.0-or-later
#include "keychron.h"

// Colors for Keychron's per-key effect
HSV default_per_key_led[RGB_MATRIX_LED_COUNT] = {{HSV_RED}, {HSV_YELLOW}, {HSV_BLUE}, {HSV_BLUE}};

// Regions for Keychron's mixed effect
uint8_t default_region[RGB_MATRIX_LED_COUNT] = {0, 0, 1, 1};

void keyboard_pre_init_kb(void) {
    // The original firmware keeps these four pins low. What they do is not known.
    static const pin_t low_pins[] = {B12, B13, B14, B15, LIGHTS_POWER_PIN};
    for (uint8_t i = 0; i < ARRAY_SIZE(low_pins); i++) {
        gpio_write_pin_low(low_pins[i]);
        gpio_set_pin_output(low_pins[i]);
    }

    keyboard_pre_init_user();
}

void keyboard_post_init_kb(void) {
    keychron_common_init();
    keyboard_post_init_user();
}

// Runs all the time while the PC is awake.
void keychron_task_kb(void) {
    gpio_write_pin(LIGHTS_POWER_PIN, rgb_matrix_is_enabled());
}

void suspend_power_down_keychron_kb(void) {
    gpio_write_pin_low(LIGHTS_POWER_PIN);
}
