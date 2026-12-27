# F4 Studio

[F4 Studio](https://complexity.zone/f4studio/) is a web app for writing small C programs for the Keychron F4 HE 8K, a
keypad with four magnetic keys. A program can send keys, text and mouse movements, react to how deep each key is, and
control the light below each key. The compiler and a simulator run in the page, so you can try a program without the
keypad. If you prefer to let an AI write the program, VIBE turns your idea into a prompt for it.

In Chrome or Edge on a computer, F4 Studio can also run your program on a real F4. The keypad then needs the Studio
firmware, which the page can install. The page first saves a copy of the firmware that is on the keypad, so that you can
go back. F4 Studio is not made by Keychron.

The app is in `index.html`. How it was built and tested is in
[its own notes](../../reference/keychron-f4-he-8k/keychron-f4-studio/README.md). The rest of this file is about the
keypad: opening it to find out which chip it uses, making a backup of its firmware, and preparing new firmware. All of
that was done on 27 December 2026.

![The two boards side by side, with the main chip at the top right](img/keychron-f4-he.jpg)

_Left: the lower board, on its metal plate, with the lights and the sockets. Right: the upper board, turned over, with
the main chip (U1)._

## The chip

The keypad has one main chip, an Artery AT32F405RCT7-7. The CPU and the memory are both inside it.

| Item  | Value                                    | Where this comes from                                  |
| ----- | ---------------------------------------- | ------------------------------------------------------ |
| Chip  | Artery AT32F405                          | Bootloader USB ID, and the text `AT32F405` in firmware |
| Model | AT32F405RCT7-7                           | Keychron's specifications; the 64-pin package fits     |
| CPU   | ARM Cortex-M4F, up to 216 MHz            | [Artery][artery]                                       |
| Flash | 256 KB, as 128 blocks of 2 KB            | Reported by the chip's own bootloader                  |
| SRAM  | 102 KB (96 + 6 KB)                       | [Artery][artery]                                       |
| USB   | High speed, for polling at up to 8000 Hz | [Artery][artery] and Keychron's specifications         |

There is no printed marking on the chip. The firmware can also use a small external memory chip (see [Pins](#pins)), but
no such chip was recognised on the boards.

## What was done

### 1. Opening the keypad

1. Pulled off the keycaps and switches. The metal plate has no screws on top. The three round marks on it are the heads
   of threaded posts.
2. Peeled off the rubber pad on the bottom, and took the boards out of the case.
3. Unplugged the upper board from the lower board. Two plug-in connectors join them: JP1 with 6 pins and JP2 with 8
   pins.

The main chip is on the underside of the upper board. That board also has four pads for a debug probe, labelled `V`,
`GND`, `SWDIO` and `SWCLK`.

### 2. Identifying the chip over USB

The chip has no marking, so its built-in bootloader was used to identify it.

1. Put the boards back together.
2. Started the bootloader: unplugged the keypad, held the reset button, plugged the keypad in, and let go. The reset
   button is under the small hole in the plate, between the LD3 and LD4 key positions.
3. Read the USB ID.

| Mode       | USB ID      | Name                |
| ---------- | ----------- | ------------------- |
| Normal     | `3434:0464` | `Keychron F4 HE 8K` |
| Bootloader | `2E3C:DF11` | `DFU in FS Mode`    |

`2E3C:DF11` is the ID of the factory bootloader in Artery's AT32 chips. According to the [QMK documentation][qmk-docs],
this bootloader cannot be changed or erased.

To go back to normal mode, unplug the keypad and plug it in again without the reset button. After this step, all four
keys and lights worked.

### 3. Making the backup

1. Installed the WinUSB driver for `2E3C:DF11` with [Zadig 2.9][zadig]. This driver only affects bootloader mode.
2. Listed the memory of the chip. The tool is the copy of `dfu-util` that comes with the Arduino IDE.

   ```powershell
   $dfu = "$env:LOCALAPPDATA\Arduino15\packages\arduino\tools\dfu-util\0.10.0-arduino1\dfu-util.exe"
   & $dfu -d 2E3C:DF11 -l
   ```

3. Copied the whole flash twice. The two copies were identical.

   ```powershell
   & $dfu -d 2E3C:DF11 -a 0 -s 0x08000000:262144 -U flash1.bin
   ```

4. Copied the option bytes, which hold the chip's configuration.

   ```powershell
   & $dfu -d 2E3C:DF11 -a 1 -s 0x1FFFF800:512 -U option-bytes.bin
   ```

These commands only read the chip. The chip is not locked against reading.

### 4. Finding the pins

1. Disassembled the firmware from the backup with `arm-none-eabi-objdump`, which also comes with the Arduino IDE.
2. Compared the code with Keychron's published source for its other magnetic keyboards, in
   [Keychron's version of QMK][qmk]. The firmware of the F4 is built from much of the same code.
3. Listed every pin that the firmware sets up.

## The backup

The files are in
[reference/keychron-f4-he-8k/keychron-f4-he-8k-backup](../../reference/keychron-f4-he-8k/keychron-f4-he-8k-backup/).
They are outside `src` so that the website does not publish Keychron's firmware.

| File                            | Contents                                           |
| ------------------------------- | -------------------------------------------------- |
| `f4-he-8k-full-flash-256KB.bin` | The whole flash, from `0x08000000` to `0x0803FFFF` |
| `f4-he-8k-option-bytes.bin`     | The option bytes, for reference only               |
| `README.txt`                    | Short restore notes                                |

SHA-256 of the full flash file: `E0C19343644914AC9614CD45AFECAE10047FCAFB4A81934A10BB1014C51A0E32`

What the flash contains:

| Offset                 | Size   | Contents                                          |
| ---------------------- | ------ | ------------------------------------------------- |
| `0x00000` to `0x197FF` | 102 KB | The firmware, with build date 2026-08-04 12:22:16 |
| `0x1E800` to `0x1FFFF` | 6 KB   | The saved settings                                |
| Everything else        | 148 KB | Empty                                             |

### Restoring

Start the bootloader as described above, then run this in the backup folder:

```powershell
& $dfu -d 2E3C:DF11 -a 0 -s 0x08000000:leave -D f4-he-8k-full-flash-256KB.bin
```

This was tested on 27 December 2026. The backup was written without errors, and the flash was read back and was
identical to the file. The keypad then started in normal mode, and all four keys and lights worked. The keypad still had
its original firmware at that moment.

Later that day, the backup also replaced other firmware: the page of Keychron F4 Studio put it back in place of the
Studio firmware, and read it back without differences. The keypad started by itself with the original firmware. A copy
that the page then made was identical to the backup.

- Use this file only for this keypad.
- Do not write the option bytes back.
- Do not use the `unprotect` or `mass-erase` options of `dfu-util`. They erase the flash.

## Pins

These pins come from reading the firmware. They have not been measured on the boards, but the keys and lights work with
the QMK build, which uses the sensor pins and the two light pins from these tables.

The keys form a grid of 2 by 2. Left and right are as seen from the side with the Keychron logo, and the front row is
the one nearest to the logo.

| Key         | Row, column | Light     | Sensor pin | ADC1 channel | Default key |
| ----------- | ----------- | --------- | ---------- | ------------ | ----------- |
| Back left   | 0, 0        | 0 (`LD1`) | `PB0`      | 8            | Keypad 1    |
| Back right  | 0, 1        | 1 (`LD2`) | `PA3`      | 3            | Keypad 2    |
| Front left  | 1, 0        | 2 (`LD3`) | `PA5`      | 5            | Keypad 3    |
| Front right | 1, 1        | 3 (`LD4`) | `PA4`      | 4            | Keypad 4    |

Each sensor has its own pin, so the firmware does not have to switch between rows or columns.

| Function              | Pins                      | Details                                                                  |
| --------------------- | ------------------------- | ------------------------------------------------------------------------ |
| Light data            | `PA7`                     | Four WS2812-type lights in one chain, order green-red-blue, sent by SPI1 |
| Light power           | `PB3`                     | High is on, low is off                                                   |
| External memory (I2C) | `PA8` clock, `PC9` data   | I2C3, address `0x51`, addresses of 2 bytes                               |
| External memory lock  | `PA9`                     | Low while writing                                                        |
| Unclear               | `PB12` to `PB15`          | Outputs, always low                                                      |
| Unclear               | `PC6`, `PC7`, `PC8`       | Outputs for the Windows, Mac and Caps Lock lights on other keyboards     |
| Debug                 | `PA13` data, `PA14` clock | The standard pins for `SWDIO` and `SWCLK`; not set up by the firmware    |

In Keychron's published code, the external memory holds the calibration of the sensors, with a second copy in the saved
settings. The backup does not include the external memory.

## Options for new firmware

The keypad now runs the Studio firmware, which is the [QMK build](#a-qmk-build) below with a loader for programs. The page
of [Keychron F4 Studio](https://complexity.zone/f4studio/) installs it, and can put back a copy of the original.

| Option                           | Notes                                                                           |
| -------------------------------- | ------------------------------------------------------------------------------- |
| [Keychron Launcher][launcher]    | Changes keys, macros and switch settings in the browser. Needs no new firmware. |
| [Keychron's version of QMK][qmk] | Supports the AT32F405 and magnetic switches. See [below](#a-qmk-build).         |
| [libhmk][libhmk]                 | Supports the AT32F405 at 8000 Hz, but not the lights.                           |
| Own firmware                     | With Artery's tools or TinyUSB.                                                 |

[MKF][mkf], Keychron's open-source firmware for magnetic keyboards, is not an option. It is made for a different family
of chips.

## A QMK build

The F4 is not in Keychron's version of QMK, so a version for it was made. It was put on the keypad on 27 December 2026.
The files are in
[reference/keychron-f4-he-8k/keychron-f4-he-8k-qmk](../../reference/keychron-f4-he-8k/keychron-f4-he-8k-qmk/).

| File                         | Contents                                                         |
| ---------------------------- | ---------------------------------------------------------------- |
| `f4_he_8k`                   | The code for the F4. The keys are in `keymaps/default/keymap.c`. |
| `keychron-shared-code.patch` | Three small changes that the F4 needs in Keychron's shared code  |
| `build.sh`                   | Compiles the firmware in WSL. It does not touch the keypad.      |
| `f4-he-8k-qmk.bin`           | The compiled firmware, 76 KB                                     |

Keychron's code reads the sensors through a shift register, which the F4 does not use. The new code in `sensors.c` reads
the four pins directly.

The keys:

| Key         | Sends       | Use                                       |
| ----------- | ----------- | ----------------------------------------- |
| Back left   | Esc         | Stop                                      |
| Back right  | Shift + Tab | Switch the permission mode in Claude Code |
| Front left  | Windows + H | Start dictation in Windows                |
| Front right | Enter       | Accept                                    |

What was checked before it was put on the keypad:

- The chip's clock, the lights, the sensor converter and the external memory are set up in the same way as in the
  original.
- The USB name is `Keychron F4 HE 8K QMK`. The USB ID is the same as in the original, and so are the descriptions of the
  keyboard, mouse, Launcher and console interfaces.
- The code for the sensors was run on a PC with simulated sensor values. Each key worked alone and together with the
  others, and was pressed at about 1.7 mm.

What was checked on the keypad:

- The flash was read back, and was identical to the file.
- It starts, and Windows shows it as `Keychron F4 HE 8K QMK`.
- With no key pressed, the four sensors give values from 3051 to 3092. The original firmware expects about 3059.
- All four keys and lights work.

These checks were done with the first version, in which the keys sent keypad 1 to 4. The version with the keys above was
flashed later that day. It was also read back and was identical, and all four new keys work.

Differences from the original:

- It has no game controller mode.
- It does not have the newer switch modes of the original, because Keychron has not published their code.
- It does not have the original's shortcuts for holding two keys for 3 seconds (lights on or off, and factory reset).
- Holding the back left key while plugging in clears the settings of this build and starts the bootloader.
- It reads the calibration from the external memory, but never writes to it.
- It saves its settings in the last 6 KB of the flash. The saved settings of the original stay where they are.

### Flashing it

Start the bootloader as described above, then run this in the folder of the build:

```powershell
& $dfu -d 2E3C:DF11 -a 0 -s 0x08000000:leave -D f4-he-8k-qmk.bin
```

To change the keys later, edit `keymap.c`, run `build.sh` and flash the new file. Start the bootloader by holding the
back left key, not the reset button, while plugging in. The build also keeps the keys in its settings, and only replaces
them when the build date is another day. Holding the back left key clears those settings.

To go back to the original, restore the backup. The reset button starts the factory bootloader, which does not depend on
the firmware.

## Still unknown

- Whether the Keychron Launcher accepts the QMK build.
- Whether the external memory chip is on the boards. The QMK build found no calibration in it.
- Where Keychron publishes the source code or a firmware file for the F4. Neither was found in its GitHub repositories
  or on its [firmware page][firmware-page].

[artery]: https://www.arterychip.com/en/product/AT32F405.jsp
[firmware-page]: https://www.keychron.com/pages/firmware-and-json-files-of-the-keychron-he-series-keyboards
[launcher]: https://launcher.keychron.com
[libhmk]: https://github.com/peppapighs/libhmk
[mkf]: https://github.com/Keychron/MKF
[qmk]: https://github.com/Keychron/qmk_firmware
[qmk-docs]: https://github.com/qmk/qmk_firmware/blob/master/docs/flashing.md
[zadig]: https://github.com/pbatard/libwdi/releases
