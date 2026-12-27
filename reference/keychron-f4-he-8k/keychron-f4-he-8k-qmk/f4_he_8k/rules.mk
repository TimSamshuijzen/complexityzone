KEYCHRON_RGB_ENABLE = yes
USB_REPORT_INTERVAL_ENABLE = yes
USE_FPU = yes
# Keychron's own magnetic keyboards use this larger stack too.
USE_PROCESS_STACKSIZE = 0x2000

# No JOYSTICK_ENABLE and XINPUT_ENABLE (game controller mode). In Keychron's published code they change the
# numbers of the USB interfaces. Windows remembers the driver for each number of the original.
OPT_DEFS += -DANANLOG_MATRIX

# The files from Keychron's analog_matrix.mk, without two of them. sensors.c replaces analog_matrix_scan.c,
# because the F4 reads its sensors in another way. calibration_memory.c replaces eeprom_he.c, and does not
# write to the external memory.
ANALOG_MATRIX_DIR = keyboards/keychron/common/analog_matrix
SRC += \
    i2c_master.c \
    sensors.c \
    calibration_memory.c \
    profiles.c \
    $(ANALOG_MATRIX_DIR)/profile.c \
    $(ANALOG_MATRIX_DIR)/usb_descriptor_override.c \
    $(ANALOG_MATRIX_DIR)/action_regular_trigger.c \
    $(ANALOG_MATRIX_DIR)/action_rapid_trigger.c \
    $(ANALOG_MATRIX_DIR)/action_okmc.c \
    $(ANALOG_MATRIX_DIR)/action_toggle.c \
    $(ANALOG_MATRIX_DIR)/action_joystick.c \
    $(ANALOG_MATRIX_DIR)/action_xinput.c \
    $(ANALOG_MATRIX_DIR)/action_socd.c \
    $(ANALOG_MATRIX_DIR)/sqrt.c \
    $(ANALOG_MATRIX_DIR)/game_controller_common.c \
    $(ANALOG_MATRIX_DIR)/analog_matrix.c

VPATH += $(TOP_DIR)/keyboards/keychron $(ANALOG_MATRIX_DIR)

include keyboards/keychron/common/keychron_common.mk

OPT = 2
