// SPDX-License-Identifier: GPL-2.0-or-later
//
// The external memory can hold the factory calibration, and there is no backup of it. This file replaces
// Keychron's eeprom_he.c and only reads that memory. New calibration values go to the internal flash.

#include <string.h>
#include "quantum.h"
#include "i2c_master.h"
#include "eeprom_he.h"

void he_eeprom_driver_init(void) {
    i2c_init();
    // High is write-protected.
    gpio_set_pin_input_high(EXTERNAL_EEPROM_WP_PIN);
}

void he_eeprom_read_block(void *buf, const void *addr, size_t len) {
    uint8_t address[EXTERNAL_EEPROM_ADDRESS_SIZE] = {(uintptr_t)addr >> 8, (uintptr_t)addr & 0xFF};

    if (i2c_transmit(EXTERNAL_EEPROM_I2C_BASE_ADDRESS, address, sizeof(address), 100) != I2C_STATUS_SUCCESS || i2c_receive(EXTERNAL_EEPROM_I2C_BASE_ADDRESS, buf, len, 100) != I2C_STATUS_SUCCESS) {
        memset(buf, 0, len);
    }
}

void he_eeprom_driver_erase(void) {}
void he_eeprom_write_block(const void *buf, void *addr, size_t len) {}
