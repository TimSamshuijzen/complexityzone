// SPDX-License-Identifier: GPL-2.0-or-later
#include QMK_KEYBOARD_H

// The top row is the back of the keypad. The Keychron logo is at the front.
const uint16_t PROGMEM keymaps[][MATRIX_ROWS][MATRIX_COLS] = {
    // Stop, switch mode (Shift + Tab in Claude Code)
    // Dictate (Windows + H), accept
    [0] = LAYOUT(
        KC_ESC,  S(KC_TAB),
        G(KC_H), KC_ENT),
    [1] = LAYOUT(
        _______, _______,
        _______, _______),
    [2] = LAYOUT(
        _______, _______,
        _______, _______),
    [3] = LAYOUT(
        _______, _______,
        _______, _______),
};
