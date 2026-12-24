# Rooms

`index.html` is a self-contained page with no dependencies. It shows two rooms that you can walk through, with one door
between them: a study in the hills at night, and the control room of a spaceship in orbit around a planet. All shapes,
pictures and sounds are made by the code in the page. Only the light is calculated beforehand, by
`tools/bake-light.mjs`, and stored in the page.

The page loads nothing from outside. Open it from a server or straight from disk. It needs WebGL 2.

## Walking around

| Input               | What it does              |
| ------------------- | ------------------------- |
| W A S D, arrow keys | walk (with Shift: faster) |
| mouse               | look around               |
| scroll              | look closer               |
| click, or E         | touch, read, sit, switch  |
| Esc                 | free the mouse            |
| M                   | sound on or off           |
| H                   | show the controls         |

On a touch screen, the left thumb walks, the right thumb looks around, and a tap touches. If the browser does not let
the page hold the mouse, drag to look around and click to touch.

## What is in the rooms

There are 86 things to touch. Some of them:

- **The study:** the telescope, the record player, the Curta, the blackboard, the open notebook, the books, the orrery,
  the fire, the lamps and the cat.
- **The control room:** the hologram table, the terminal, the tape deck, the receiver, the telephone, the time lever,
  the Game of Life, the prime sieve, the Lorenz attractor, ζ on the critical line, and a red button.

The record player plays seven loops of 17, 19, 23, 29, 31, 37 and 53 seconds. These are different primes, so the same
music returns only after their product, which is 415 years. The loops and their notes are in `LOOPS` in the code.

## The code

The script in `index.html` has numbered sections, each with a title in a comment:

| Section | Contents                                                       |
| ------- | -------------------------------------------------------------- |
| 1–3     | vectors and matrices, materials, the geometry builder          |
| 4, 4b   | WebGL and shaders, pictures drawn for the textures             |
| 5       | the study                                                      |
| 6, 7    | the ship: lettering and signs, then the room itself            |
| 8, 9    | the views from the windows, the screens and the hologram       |
| 10      | sound                                                          |
| 11      | baked light and drawing                                        |
| 12–14   | what moves by itself, walking and sitting, what things do      |
| 15, 16  | mouse, keys, thumbs and captions, then the start and main loop |

Sizes are in metres. The study is at negative x and the ship at positive x, with the door between them at x = 0.

The study is 9.6 by 7.4 metres. Its walls are in `rooms`, and nearly everything in it is placed from the walls or from
the fireplace (`HEARTH`). The control room is 8.9 by 7.4 metres, with its half width in `HALF`, the start of the folded
window wall in `BOW` and the width of the bays along the walls in `PITCH`.

## The light

The light is in the `<script type="text/plain" id="light-…">` blocks. Calculate it again after a change to anything that
stands still in the rooms: shapes, places, colours and lamps. Moving parts, pictures, screens, the views, captions and
sound do not need it.

The page does not notice every such change. It compares only the number and the size of the surfaces:

- If those differ, the page ignores the stored light and shows the rooms in a plain, flat light.
- If you only move something, or change a colour or a lamp, the page keeps the old light. Shadows then stay in the old
  place, and nothing warns you.

### Requirements

- [Node.js](https://nodejs.org/) 22 or later.
- Google Chrome with WebGPU. The tool looks for it in `C:/Program Files/Google/Chrome/Application/chrome.exe`. Set the
  `CHROME` environment variable if it is somewhere else.

### Calculate the light

From the repository root:

```bash
node src/rooms/tools/bake-light.mjs 1024
```

The number is how many light paths are followed for each point; without it, the tool uses 768. The light now in the page
was made with 1024, which took 18 minutes. For a quick look, 64 takes about a minute and a half and gives a grainier result.

The tool writes the light into `index.html` and replaces the old light. To try something first, give it a copy of the
page:

```bash
node src/rooms/tools/bake-light.mjs 64 path/to/copy.html
```

## After editing

- Do not run Prettier on the whole file, because of the long light blocks. The script was formatted on its own, with
  `--print-width 120`.
- Open the page with `#test` after the address to get `window.__rooms` in the console, with the player, the things and
  the sound. The page then draws nothing until you call `requestAnimationFrame(__rooms.frame)`.
- Everything in `src/` is published by the site's deploy workflow, including this file and `tools/`.
