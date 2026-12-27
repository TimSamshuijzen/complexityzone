// SPDX-License-Identifier: GPL-2.0-or-later
#include "quantum.h"
#include "analog_matrix.h"

const matrix_row_t analog_matrix_mask[MATRIX_ROWS] = {0b11, 0b11};

uint8_t profile_gobal_mode[PROFILE_COUNT] = {AKM_REGULAR, AKM_RAPID, AKM_RAPID};

// 0 = the key uses the mode of its profile
const uint16_t default_profiles[PROFILE_COUNT][MATRIX_ROWS][MATRIX_COLS] = {0};
