# Keychron F4 HE 8K

Notes on opening the Keychron F4 HE 8K, a keypad with four magnetic keys, to find out which chip it uses, and on making
a backup of its firmware. All of this was done on 27 December 2026.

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

There is no printed marking on the chip, and no separate memory chip was found on either board.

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
| `0x1F000` to `0x1FFFF` | 4 KB   | Probably the saved settings                       |
| Everything else        | 150 KB | Empty                                             |

### Restoring

**This has not been tested.** Start the bootloader as described above, then run this in the backup folder:

```powershell
& $dfu -d 2E3C:DF11 -a 0 -s 0x08000000:leave -D f4-he-8k-full-flash-256KB.bin
```

- Use this file only for this keypad.
- Do not write the option bytes back.
- Do not use the `unprotect` or `mass-erase` options of `dfu-util`. They erase the flash.

## Options for new firmware

Nothing has been written to the keypad yet.

| Option                           | Notes                                                                           |
| -------------------------------- | ------------------------------------------------------------------------------- |
| [Keychron Launcher][launcher]    | Changes keys, macros and switch settings in the browser. Needs no new firmware. |
| [Keychron's version of QMK][qmk] | Supports the AT32F405 and magnetic switches. The F4 is not in it.               |
| [libhmk][libhmk]                 | Supports the AT32F405 at 8000 Hz, but not the lights.                           |
| Own firmware                     | With Artery's tools or TinyUSB.                                                 |

[MKF][mkf], Keychron's open-source firmware for magnetic keyboards, is not an option. It is made for a different family
of chips.

## Still unknown

- Which pins of the chip connect to the four sensors and the four lights. New firmware needs this. It could come from
  Keychron's source code, from tracing the boards, or from studying the backup.
- Whether the backup can be restored.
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
