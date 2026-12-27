Keychron F4 HE 8K - firmware backup, made 2026-12-27

f4-he-8k-full-flash-256KB.bin   whole flash, 0x08000000 to 0x0803FFFF, settings included
f4-he-8k-option-bytes.bin       chip option bytes, for reference only (do not write these back)

SHA256 of the full flash file:
E0C19343644914AC9614CD45AFECAE10047FCAFB4A81934A10BB1014C51A0E32

Chip: Artery AT32F405, 256 KB flash. Build date in the firmware: 2026-08-04 12:22:16

To restore:
1. Unplug the keypad, hold the reset button (small hole between the two front keys), plug it in, let go.
2. In PowerShell, in this folder:
   & "$env:LOCALAPPDATA\Arduino15\packages\arduino\tools\dfu-util\0.10.0-arduino1\dfu-util.exe" -d 2E3C:DF11 -a 0 -s 0x08000000:leave -D f4-he-8k-full-flash-256KB.bin
3. Unplug it and plug it in again.

Tested on 2026-12-27: this backup was written to the keypad and read back, and was identical. All keys and
lights worked afterwards. The keypad still had its original firmware at that moment. Restoring over other
firmware, such as the QMK build in keychron-f4-he-8k-qmk, has not been tested yet.

Only for this keypad. Never use the "unprotect" or "mass-erase" options.
