// SPDX-License-Identifier: GPL-3.0-only
// Copyright (C) 2026 Tim Samshuijzen
//
// The few functions of a C library that the F4 firmware needs. Clang also calls the __aeabi_ names itself.
#include <stddef.h>
#include <stdint.h>

void *memcpy(void *restrict to, const void *restrict from, size_t size) {
    uint8_t       *t = to;
    const uint8_t *f = from;
    if ((((uintptr_t)t | (uintptr_t)f) & 3) == 0) {
        for (; size >= 4; size -= 4, t += 4, f += 4) *(uint32_t *)t = *(const uint32_t *)f;
    }
    while (size--) *t++ = *f++;
    return to;
}

void *memmove(void *to, const void *from, size_t size) {
    uint8_t       *t = to;
    const uint8_t *f = from;
    if (t <= f || t >= f + size) return memcpy(to, from, size);
    while (size--) t[size] = f[size];
    return to;
}

void *memset(void *to, int value, size_t size) {
    uint8_t *t    = to;
    uint32_t word = (uint8_t)value * 0x01010101u;
    for (; size && ((uintptr_t)t & 3); size--) *t++ = (uint8_t)value;
    for (; size >= 4; size -= 4, t += 4) *(uint32_t *)t = word;
    while (size--) *t++ = (uint8_t)value;
    return to;
}

int memcmp(const void *a, const void *b, size_t size) {
    const uint8_t *x = a, *y = b;
    for (; size; size--, x++, y++) {
        if (*x != *y) return *x - *y;
    }
    return 0;
}

size_t strlen(const char *text) {
    const char *end = text;
    while (*end) end++;
    return (size_t)(end - text);
}

// The order of the arguments of the __aeabi_memset functions differs from that of memset.
void __aeabi_memcpy(void *to, const void *from, size_t size) { memcpy(to, from, size); }
void __aeabi_memcpy4(void *to, const void *from, size_t size) { memcpy(to, from, size); }
void __aeabi_memcpy8(void *to, const void *from, size_t size) { memcpy(to, from, size); }
void __aeabi_memmove(void *to, const void *from, size_t size) { memmove(to, from, size); }
void __aeabi_memmove4(void *to, const void *from, size_t size) { memmove(to, from, size); }
void __aeabi_memset(void *to, size_t size, int value) { memset(to, value, size); }
void __aeabi_memset4(void *to, size_t size, int value) { memset(to, value, size); }
void __aeabi_memset8(void *to, size_t size, int value) { memset(to, value, size); }
void __aeabi_memclr(void *to, size_t size) { memset(to, 0, size); }
void __aeabi_memclr4(void *to, size_t size) { memset(to, 0, size); }
void __aeabi_memclr8(void *to, size_t size) { memset(to, 0, size); }

// Memory: blocks from the memory of ChibiOS, as newlib does it. A freed block is used again for a request that
// fits in it. Like in newlib without its locks, only one thread may use this.
void *chCoreAllocFromBase(size_t size, unsigned align, size_t offset);

typedef struct block {
    struct block *next;
    size_t        size;
} block_t;

static block_t *free_blocks;

void *malloc(size_t size) {
    size = (size + 7) & ~(size_t)7;
    for (block_t **link = &free_blocks; *link; link = &(*link)->next) {
        block_t *block = *link;
        if (block->size >= size) {
            *link = block->next;
            return block + 1;
        }
    }
    block_t *block = chCoreAllocFromBase(sizeof(block_t) + size, 8, 0);
    if (!block) return NULL;
    block->size = size;
    return block + 1;
}

void free(void *memory) {
    if (!memory) return;
    block_t *block = (block_t *)memory - 1;
    block->next    = free_blocks;
    free_blocks    = block;
}

void *calloc(size_t count, size_t size) {
    if (size && count > SIZE_MAX / size) return NULL;
    void *memory = malloc(count * size);
    if (memory) memset(memory, 0, count * size);
    return memory;
}

// The table behind isdigit() and its family in newlib's ctype.h: entry 0 is for EOF, entry c + 1 for character c.
enum { U = 1, L = 2, N = 4, S = 8, P = 16, C = 32, X = 64, B = 128 };
const char _ctype_[1 + 256] = {
    [1 ... 9] = C, [10 ... 14] = C | S, [15 ... 32] = C, [33] = (char)(S | B), [34 ... 48] = P, [49 ... 58] = N,
    [59 ... 65] = P, [66 ... 71] = U | X, [72 ... 91] = U, [92 ... 97] = P, [98 ... 103] = L | X, [104 ... 123] = L,
    [124 ... 127] = P, [128] = C,
};

static uint32_t seed = 1;
void srand(unsigned value) { seed = value; }
int  rand(void) {
    seed = seed * 1103515245u + 12345u;
    return (int)((seed >> 1) & 0x7FFFFFFF);
}

char *itoa(int value, char *text, int base) {
    char     digits[33], *out = text;
    int      n = 0;
    unsigned v = (value < 0 && base == 10) ? 0u - (unsigned)value : (unsigned)value;
    if (value < 0 && base == 10) *out++ = '-';
    do { digits[n++] = "0123456789abcdefghijklmnopqrstuvwxyz"[v % (unsigned)base]; } while (v /= (unsigned)base);
    while (n) *out++ = digits[--n];
    *out = 0;
    return text;
}

void abort(void) {
    for (;;) { }
}
