# Rooms

`index.html` is a self-contained page with no dependencies. It shows four rooms that you can walk through:

- a study in the hills at night,
- the control room of a spaceship in orbit around a planet,
- a deep sea observatory, 4,300 metres below the surface of the ocean,
- a white room with a model of the four rooms.

The study opens to the control room, the control room to the observatory, and the observatory to the model room. All
shapes, pictures and sounds are made by the code in the page. Only the light is calculated beforehand, by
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

The text about an object disappears after a few seconds, or sooner when you walk on or turn away.

## What is in the rooms

There are 196 things to touch. Some of them:

- **The study:** the telescope, the record player, the Curta, the blackboard, the open notebook, the books, the orrery,
  the fire and the lamps.
- **The control room:** the hologram table, the terminal, the tape deck, the receiver, the telephone, the time lever,
  the Game of Life, the prime sieve, the Lorenz attractor, ζ on the critical line, and a red button.
- **The observatory:** the round window with its searchlight, the aquarium, the microscope, the listening station with
  sonar and underwater microphones, and the window in the floor.
- **The model room:** the model of the four rooms, at a scale of 1 to 10, and the door that leads onto its table.

**The searchlight.** Sit down in the chair at the round window. The beam then goes where you look. Point at an animal to
read what it is. Now and then a megalodon swims past.

**The aquarium.** It is a small simulation of an ecosystem. Plants and algae grow in the light, barbs, danios, shrimps
and snails eat them, and pike cichlids hunt. Waste becomes food for the plants again. The screen beside it shows the
numbers.

**The microscope.** Click on it to look through it. The mouse moves the slide, scroll changes the magnification, and R
and V focus. Walk to step back. The box beside it holds two more slides.

**The model.** It is not a separate drawing. The page draws the real rooms a second time, ten times smaller, with the
ceilings left out. So the screens, the fire and the fish move in the model too. Click on a lamp in the model, and the
real lamp switches. South of the model room lies a flat panel with the name, a scale bar and a north arrow. Its four
keys switch the lights of the four rooms. The small figure in blue jeans and a white shirt stands where you stand.

**The door to the table.** It is in the south wall of the model room, near the west corner. When you walk through it,
you are the small figure, 17 centimetres tall. Two steps lead down to the table. You can walk all the way round the
model, look in through its windows, and switch the lights with the keys of the panel. The table has a raised rim, and
you cannot fall off it. Walk back up the steps and through the door, and you are in the model room again at your own
size.

**The record player.** Click on it. The arm swings over the record, and the music starts when the needle is in the
groove. It plays seven loops of 17, 19, 23, 29, 31, 37 and 53 seconds. These are different primes, so the same music
returns only after their product, which is 415 years. The loops and their notes are in `LOOPS` in the code.

## The code

The script in `index.html` has numbered sections, each with a title in a comment:

| Section | Contents                                                       |
| ------- | -------------------------------------------------------------- |
| 1–3     | vectors and matrices, materials, the geometry builder          |
| 4, 4b   | WebGL and shaders, pictures drawn for the textures             |
| 5       | the study                                                      |
| 6, 6b   | lettering and signs, charts and papers for the observatory     |
| 7       | the ship                                                       |
| 7b–7f   | the observatory: hull, aquarium, microscope, laboratory, sonar |
| 7g, 7h  | the model room, the doors of the observatory                   |
| 8, 8b   | the views from the windows: hills and planet, the deep sea     |
| 9       | the screens and the hologram                                   |
| 9b–9d   | life in the aquarium, the world in the microscope, sonar       |
| 10, 10b | sound                                                          |
| 11      | baked light and drawing                                        |
| 12–14   | what moves by itself, walking and sitting, what things do      |
| 15, 16  | mouse, keys, thumbs and captions, then the start and main loop |

Sizes are in metres. The study is at negative x and the ship at positive x, with the door between them at x = 0. The
observatory lies behind the ship, at positive z. The model room lies behind the study and has a wall in common with it,
but no door.

`rooms` holds the four rooms: their walls, their light and their lamps. `doors` holds the three doors between them, and
`gate` is the door to the table. A lamp that can be switched is a `bulb` with a key, and a `thing` with the same key as
its `lamp`.

The study is 9.6 by 7.4 metres. Its walls are in `rooms`, and nearly everything in it is placed from the walls or from
the fireplace (`HEARTH`). The control room is 8.9 by 7.4 metres, with its half width in `HALF`, the start of the folded
window wall in `BOW` and the width of the bays along the walls in `PITCH`. `PANE` holds the outlines of its windows,
which the outer wall of the 1:10 model uses too. The observatory is 8.75 by 7.2 metres; `SIDE` is the shape of its hull
and `FRAMES` are the places of its ribs. The model room is 6.8 by 5.6 metres.

On the table, `player.small` is true. The place of the player is still counted in the metres of the rooms, so that
walking and the steps work as everywhere else. Only the camera is moved to the matching point of the model (`MINI`).
While the door is open, `drawWorld` makes the picture on the other side of it with a second camera. `footing` is the
height of the ground on the table, and `around` holds what the figure cannot walk through.

What hangs under a ceiling is put inside `G.lid`, so that the model can leave it out.

## The light

The light is in the `<script type="text/plain" id="light-…">` blocks. Calculate it again after a change to anything that
stands still in the rooms: shapes, places, colours and lamps. Moving parts, pictures, screens, the views, captions and
sound do not need it.

The page does not notice every such change. It compares only the number and the size of the surfaces:

- If those differ, the page ignores the stored light and shows the rooms in a plain, flat light.
- If you only move something, or change a colour or a lamp, the page keeps the old light. Shadows then stay in the old
  place, and nothing warns you.

### Walls that other things stand against

Make such a wall with `G.quad`, with `cutOut` in the observatory if it has another outline, for example with a round
hole, or with `pierced` if it has a window. The light on it is stored as a picture, and the tool repairs the points in
that picture that lie inside a frame, a panel or a pipe. `G.surf` stores the light only in its corner points. A corner
point inside another thing stays dark, and the wall gets a dark, ragged patch around it.

### How the light is stored

- `light-0` to `light-3` are four pictures (WebP) with the light on the flat surfaces: three groups of lamps, and the
  direction of the light. Every surface has its own rectangle in them, a chart.
- `light-r` holds the darkest and the brightest value of every chart. Each chart uses the full range of its picture, and
  the page puts it back in its own range at the start. Without this, the compression leaves blocks of faint colour on
  dim white walls.
- `light-v` holds the light on everything else, in the corner points of the shapes.
- `light-key` tells for which shapes the light was calculated.

### Requirements

- [Node.js](https://nodejs.org/) 22 or later.
- Google Chrome with WebGPU. The tool looks for it in `C:/Program Files/Google/Chrome/Application/chrome.exe`. Set the
  `CHROME` environment variable if it is somewhere else.

### Calculate the light

From the repository root:

```bash
node src/rooms/tools/bake-light.mjs
```

A number after the command sets how many light paths are followed for each point. Without it, the tool uses 768. The
light now in the page was made with 1024, which took 34 minutes. Only the white inner ring of the round window was made
with 16,384: it is so close to the bright water that fewer paths give it a cloudy light. For a quick look, 32 gives a
grainy result in a few minutes.

To look at one room only, set `ROOM` to 0 (study), 1 (ship), 2 (observatory) or 3 (model room). The other rooms are then
dark.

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
