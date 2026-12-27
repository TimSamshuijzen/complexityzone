// f4_link.h - the memory that the F4 firmware and a program share. It is at the start of the program.
#ifndef F4_LINK_H
#define F4_LINK_H

#include <stdint.h>

#define F4_MEMORY 0x20008000        // the 64 KB that a program can use: first the stack, then the program
#define F4_MEMORY_SIZE 0x10000
#define F4_STACK_SIZE 0x2000
#define F4_PROGRAM (F4_MEMORY + F4_STACK_SIZE)
#define F4_PROGRAM_SIZE (F4_MEMORY_SIZE - F4_STACK_SIZE)
#define F4_MAGIC 0x31503446         // "F4P1". The 1 is the version of this file

enum { F4_NEW_KEYS = 1, F4_NEW_MEDIA = 2, F4_NEW_MOUSE = 4, F4_NEW_SAVED = 8 };

typedef struct {
  uint32_t magic;
  uint32_t id;                      // programs with the same id share the numbers of f4_save()
  void (*start)(void);              // the firmware calls this once,
  void (*step)(void);               // and then this each millisecond
  // from the firmware
  float travel[4];                  // of the keys, in mm
  uint32_t random;                  // a different number at each start
  int32_t saved[16];                // the numbers of f4_save(), also back to the firmware
  // to the firmware
  uint32_t light[4];                // the level in the high byte, then red, green and blue
  uint32_t news;                    // F4_NEW_...: what changed in this step
  uint8_t modifiers, keys[6];
  uint8_t buttons;
  int8_t right, down, scroll;       // of the mouse, in this step
  uint8_t text_lost;                // there was more text than fits
  uint16_t media;
  uint16_t text_length;
  char text[1024];                  // the lines of f4_print() in this step, each with \n
} f4_link_t;

#endif
