// SPDX-License-Identifier: GPL-2.0-or-later
#pragma once

/* Switches. These numbers come from the original F4 firmware. */
#define FULL_TRAVEL_UNIT 35 // 3.5 mm
#define BOTTOM_DEAD_ZONE 33
#define DEFAULT_ACTUATION_POINT 17 // 1.7 mm
#define DEFAULT_ZERO_TRAVEL_VALUE 3059
#define DEFAULT_FULL_RANGE 1226
#define REF_ZERO_TRAVEL 3059
#define REF_FULL_TRAVEL 1833
#define ZERO_TRAVEL_DEAD_ZONE 3
#define BOTTOM_JITTER 40

/* Sensor value to travel in mm. */
#define TRAVEL_POLYNOMIAL(x) (336.60135f + (x) * (-0.72355896f + (x) * (6.2665215e-4f + (x) * (-2.7028344e-7f + (x) * (5.8046352e-11f + (x) * -4.9766298e-15f)))))

/* External memory with the factory calibration */
#define I2C_DRIVER I2CD3
#define I2C1_SCL_PIN A8
#define I2C1_SDA_PIN C9
#define EXTERNAL_EEPROM_WP_PIN A9

/* Lights */
#define LIGHTS_POWER_PIN B3
#define WS2812_SPI_DRIVER SPID1
#define WS2812_SPI_MOSI_PAL_MODE 5
#define WS2812_SPI_DIVISOR 64
#define WS2812_TRST_US 200
#define PROFILE_LED_MATRIX_LIST \
    { 0, 1, 2 }

/* Larger keyboards select a profile with Fn + P + a letter. Column 7 does not exist here, so that is off. */
#define PROF_TRIG_KEY_ROW 0
#define PROF_TRIG_KEY_COL 7
#define PROF_1_KEY_ROW 0
#define PROF_2_KEY_ROW 0
#define PROF_3_KEY_ROW 0

/* Larger keyboards reset with Fn + J + Z. Those keys do not exist here either. */
#define J_KEY_ROW 0
#define Z_KEY_ROW 0

#include "eeconfig_kb.h"
