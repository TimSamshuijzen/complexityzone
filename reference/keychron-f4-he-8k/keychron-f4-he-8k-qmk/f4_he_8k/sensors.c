// SPDX-License-Identifier: GPL-2.0-or-later
//
// Reads the four Hall sensors. This replaces Keychron's analog_matrix_scan.c, which is for STM32 chips and
// for keyboards that select one column at a time. On the F4 each sensor has its own pin.

#include "quantum.h"
#include "analog_matrix.h"

#define KEY_COUNT (MATRIX_ROWS * MATRIX_COLS)

extern matrix_row_t       raw_matrix[MATRIX_ROWS];
extern matrix_row_t       matrix[MATRIX_ROWS];
extern matrix_row_t       game_controller_matrix[MATRIX_ROWS];
extern matrix_row_t       okmc_matrix[MATRIX_ROWS];
extern const matrix_row_t analog_matrix_mask[];

// Used by Keychron's analog matrix code
matrix_row_t analog_raw_matrix[MATRIX_ROWS];
matrix_row_t changed_matrix[MATRIX_ROWS];
matrix_row_t virtual_matrix[MATRIX_ROWS];

static adcsample_t samples[KEY_COUNT];
static uint16_t    smoothed[KEY_COUNT];

// The order is row 0 column 0, row 0 column 1, row 1 column 0, row 1 column 1.
static const pin_t sensor_pins[KEY_COUNT] = {B0, A3, A5, A4};

static const ADCConversionGroup sensor_group = {
    .circular     = false,
    .num_channels = KEY_COUNT,
    .spt2         = ADC_SPT2_CSPT_AN8(ADC_SAMPLE_239P5) | ADC_SPT2_CSPT_AN3(ADC_SAMPLE_239P5) | ADC_SPT2_CSPT_AN5(ADC_SAMPLE_239P5) | ADC_SPT2_CSPT_AN4(ADC_SAMPLE_239P5),
    .osq3         = ADC_OSQ3_OSN1_N(ADC_CHANNEL_IN8) | ADC_OSQ3_OSN2_N(ADC_CHANNEL_IN3) | ADC_OSQ3_OSN3_N(ADC_CHANNEL_IN5) | ADC_OSQ3_OSN4_N(ADC_CHANNEL_IN4),
};

static void read_sensors(void) {
    adcConvert(&ADCD1, &sensor_group, samples, 1);

    // Same as the original: small changes are smoothed, large changes are used at once.
    for (uint8_t i = 0; i < KEY_COUNT; i++) {
        int16_t change = samples[i] - smoothed[i];
        if (abs(change) <= 8) {
            change >>= 4;
        } else if (abs(change) <= 45) {
            change >>= 3;
        }
        smoothed[i] += change;
    }
}

void matrix_init_custom(void) {
    for (uint8_t i = 0; i < KEY_COUNT; i++) {
        palSetLineMode(sensor_pins[i], PAL_MODE_INPUT_ANALOG);
    }
    adcStart(&ADCD1, NULL);

    // The first readings can be wrong.
    for (uint8_t i = 0; i < 5; i++) {
        read_sensors();
    }

    analog_matrix_init();
}

bool matrix_scan_custom(matrix_row_t current_matrix[]) {
    matrix_row_t previous[MATRIX_ROWS];
    memcpy(previous, raw_matrix, sizeof(previous));
    memcpy(virtual_matrix, matrix, sizeof(virtual_matrix));

    // The original also waits 80 us in each scan. The strength of the smoothing depends on it.
    wait_us(80);
    read_sensors();

    for (uint8_t row = 0; row < MATRIX_ROWS; row++) {
        matrix_row_t pressed = 0;
        for (uint8_t col = 0; col < MATRIX_COLS; col++) {
            update_raw_value(row, col, smoothed[row * MATRIX_COLS + col]);
            if (analog_matrix_get_key_state(row, col)) {
                pressed |= 1 << col;
            }
        }
        changed_matrix[row]    = analog_raw_matrix[row] ^ pressed;
        analog_raw_matrix[row] = pressed;
    }

    // Copies analog_raw_matrix to raw_matrix, with the rules for opposite keys.
    analog_matrix_task();

    for (uint8_t row = 0; row < MATRIX_ROWS; row++) {
        raw_matrix[row] &= analog_matrix_mask[row];
        virtual_matrix[row] |= game_controller_matrix[row] | okmc_matrix[row];
    }

    return memcmp(raw_matrix, previous, sizeof(previous)) != 0;
}
