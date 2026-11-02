"""Draws the gate-level SHA-256 round of sha-256-round-trip.html as a PNG circuit diagram.

The gate list is not copied: Node runs the app's own buildBitCircuit(), so the image follows changes to the app. The
values beside the wires are round 1 (t = 0) of MESSAGE, and the script checks that the drawn gates turn the input into
the FIPS 180-4 round output.

Needs Node.js, Python 3 with Pillow, and the Windows fonts Segoe UI, Segoe UI Symbol and Consolas.

Usage (from the repository root):
  python src/reversible-sha-256/tools/draw-circuit.py             (writes sha-256-round-1.png)
  python src/reversible-sha-256/tools/draw-circuit.py <out.png>
"""
import json
import subprocess
import sys
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

FOLDER = Path(__file__).resolve().parent.parent
OUT = sys.argv[1] if len(sys.argv) > 1 else FOLDER / 'sha-256-round-1.png'
MESSAGE = 'The quick brown fox jumps over the lazy dog'

# ---------------------------------------------------------------- the circuit, from the app

html = (FOLDER / 'sha-256-round-trip.html').read_text(encoding='utf-8')
start = html.index('// ---------------------------------------------------------------- SHA-256 (FIPS 180-4)')
end = html.index('const circuit = buildBitCircuit();')
DUMP = """
const circuit = buildBitCircuit();
const layerOf = new Map();
circuit.layers.forEach((lay, l) => lay.forEach((g) => layerOf.set(g, l)));
const w0 = messageSchedule(%s).w[0];
console.log(JSON.stringify({
  nwires: NWIRES, carry: CARRY, depth: circuit.depth, counts: circuit.counts,
  IV, K0: ROUND_K[0], W0: w0, out0: standardRound(IV, w0, ROUND_K[0]),
  gates: circuit.gates.map((g) => ({ c: g.c, t: g.t, step: g.step, part: g.part, layer: layerOf.get(g) })),
}));
""" % json.dumps(MESSAGE)
node = subprocess.run(['node'], input=html[start:end] + DUMP, capture_output=True, text=True, encoding='utf-8',
                      check=True)
C = json.loads(node.stdout)

# ---------------------------------------------------------------- style

ROW = 10                                  # wire spacing
COL = 10                                  # gate column spacing
PHASE_GAP, STEP_GAP = 2 * COL, 5 * COL
LEFT, RIGHT, TOP, BOTTOM = 620, 560, 660, 230

# The paper's palette.
INK, MUTED, ACCENT, WARM = '#17243A', '#617184', '#008D99', '#D87834'
PART_COLOUR = {'compute': ACCENT, 'add': INK, 'uncompute': WARM}
WIRE_COLOUR = {'state': '#9AA6B4', 'scratch': '#C9B79A', 'key': '#B9C3CE'}


def font(name, size):
    return ImageFont.truetype('C:/Windows/Fonts/' + name, size)


F_TITLE, F_SUB, F_STEP, F_PART = font('segoeuib.ttf', 64), font('segoeui.ttf', 34), font('seguisb.ttf', 40), font('segoeui.ttf', 26)
F_REG, F_HEX, F_BIT, F_RULE = font('segoeuib.ttf', 40), font('consola.ttf', 26), font('consola.ttf', 8), font('segoeui.ttf', 22)
F_VALUE = font('consolab.ttf', 10)
SYMBOLS = '⊞⊕'  # not in Segoe UI: drawn in Segoe UI Symbol at the same size


def text(d, xy, s, f, fill):
    """Draws s from xy on its baseline, switching to Segoe UI Symbol for the characters Segoe UI lacks."""
    sym = font('seguisym.ttf', f.size)
    runs = []
    for ch in s:
        fc = sym if ch in SYMBOLS else f
        if runs and runs[-1][1] is fc:
            runs[-1][0] += ch
        else:
            runs.append([ch, fc])
    x, y = xy
    for run, fc in runs:
        d.text((x, y), run, font=fc, fill=fill, anchor='ls')
        x += fc.getlength(run)


# ---------------------------------------------------------------- rows: as in the app's scope, bit 31 on top

NW, CARRY = C['nwires'], C['carry']
REG = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 's', 'K', 'W']


def bit(r, i):
    return 32 * r + i


BANDS = [dict(name=REG[r], reg=r, gap=1 if r else 0, kind='state') for r in range(8)] + [
    dict(name='s', reg=8, gap=2, kind='scratch'), dict(name='carry', wire=CARRY, gap=1, kind='scratch'),
    dict(name='K₀', reg=9, gap=2, kind='key'), dict(name='W₀', reg=10, gap=1, kind='key')]
row, kind_of, nrows = [0] * NW, [''] * NW, 0
for band in BANDS:
    nrows += band['gap']
    band['wires'] = [band['wire']] if 'wire' in band else [bit(band['reg'], 31 - k) for k in range(32)]
    band['y0'] = nrows
    for w in band['wires']:
        row[w], kind_of[w] = nrows, band['kind']
        nrows += 1
    band['y1'] = nrows


def wire_y(w):
    return TOP + row[w] * ROW + ROW // 2


# ---------------------------------------------------------------- columns: one per gate, layer by layer
# A layer's gates act on different wires, but the 32 gates of a parallel layer span overlapping rows, so each gate
# gets a column of its own.

by_layer = [[] for _ in range(C['depth'])]
for g in C['gates']:
    by_layer[g['layer']].append(g)
x, prev, cols, phases, steps, parallel, layer_x = LEFT, None, [], [], [], [], []
for lay in by_layer:
    key = (lay[0]['step'], lay[0]['part'])
    if prev and key != prev:
        x += STEP_GAP if key[0] != prev[0] else PHASE_GAP
    if key != prev:
        phases.append(dict(step=key[0], part=key[1], x0=x))
    if not steps or key[0] != steps[-1]['step']:
        steps.append(dict(step=key[0], x0=x))
    layer_x.append(x)
    if len(lay) > 1:
        parallel.append((x, x + len(lay) * COL))
    for g in lay:
        cols.append((x + COL // 2, g))
        x += COL
    phases[-1]['x1'] = steps[-1]['x1'] = x
    prev = key
X_END = x
W_IMG, H_IMG = X_END + RIGHT, TOP + nrows * ROW + BOTTOM

# ---------------------------------------------------------------- round 1 (t = 0) of MESSAGE, checked against FIPS


def word(v, r):
    return sum(v[bit(r, i)] << i for i in range(32))


v_in = [0] * NW
for r, value in enumerate(C['IV'] + [0, C['K0'], C['W0']]):
    for i in range(32):
        v_in[bit(r, i)] = (value >> i) & 1
v_out = v_in[:]
for _, g in cols:
    if all(v_out[c] for c in g['c']):
        v_out[g['t']] ^= 1
# The gates come before step 8's renaming: wire a holds b', ..., g holds h', and h holds a'.
assert [word(v_out, r) for r in range(8)] == [C['out0'][(r + 1) % 8] for r in range(8)], 'gates disagree with FIPS'
assert word(v_out, 8) == 0 and v_out[CARRY] == 0, 'scratch not cleared'
assert word(v_out, 9) == C['K0'] and word(v_out, 10) == C['W0'], 'K or W changed'

# ---------------------------------------------------------------- draw

Image.MAX_IMAGE_PIXELS = None
img = Image.new('RGB', (W_IMG, H_IMG), 'white')
d = ImageDraw.Draw(img)
y_top, y_bot = TOP - ROW, TOP + nrows * ROW + ROW // 2

for x0, x1 in parallel:
    d.rectangle([x0 + 1, y_top + 4, x1 - 2, y_bot - 4], fill='#F2F5F8')
for s in steps[1:]:
    xs = s['x0'] - STEP_GAP // 2
    for y in range(TOP - 150, y_bot + 40, 16):
        d.line([xs, y, xs, y + 8], fill='#C4CCD5', width=2)
for w in range(NW):
    d.line([LEFT - 30, wire_y(w), X_END + 30, wire_y(w)], fill=WIRE_COLOUR[kind_of[w]], width=1)


def sprite(kind, colour, size, unit=ROW):
    """An anti-aliased control dot or target, drawn 16 times larger and scaled down. Its centre is pixel size // 2."""
    S = 16
    big = Image.new('L', (size * S, size * S), 0)
    bd = ImageDraw.Draw(big)
    c = size * S / 2
    if kind == 'dot':
        r = 0.23 * unit * S
        bd.ellipse([c - r, c - r, c + r, c + r], fill=255)
    else:
        r, sw = 0.43 * unit * S, 0.13 * unit * S
        bd.ellipse([c - r, c - r, c + r, c + r], outline=255, width=round(sw))
        bd.rectangle([c - r, c - sw / 2, c + r, c + sw / 2], fill=255)
        bd.rectangle([c - sw / 2, c - r, c + sw / 2, c + r], fill=255)
    return Image.new('RGB', (size, size), colour), big.resize((size, size), Image.LANCZOS)


SZ = ROW + 1 - ROW % 2  # odd, so that the centre falls on a pixel
sprites = {(k, p): sprite(k, colour, SZ) for k in ('dot', 'target') for p, colour in PART_COLOUR.items()}
for cx, g in cols:
    ys = [wire_y(w) for w in g['c'] + [g['t']]]
    d.line([cx, min(ys), cx, max(ys)], fill=PART_COLOUR[g['part']], width=1)
for cx, g in cols:
    for w, kind in [(c, 'dot') for c in g['c']] + [(g['t'], 'target')]:
        tile, mask = sprites[(kind, g['part'])]
        img.paste(tile, (cx - SZ // 2, wire_y(w) - SZ // 2), mask)

# Wire labels: name and input word on the left, output word and name on the right, and between them and the wires
# the bit numbers and each wire's input and output bit.
OUT_NAME = {r: REG[(r + 1) % 8] + '′' for r in range(8)} | {8: '0', 9: 'K₀', 10: 'W₀'}
for band in BANDS:
    yc = TOP + (band['y0'] + band['y1']) * ROW // 2
    colour = INK if band['kind'] == 'state' else MUTED
    for w in band['wires']:
        d.text((LEFT - 42, wire_y(w)), str(v_in[w]), font=F_VALUE, fill=colour, anchor='mm')
        d.text((X_END + 42, wire_y(w)), str(v_out[w]), font=F_VALUE, fill=colour, anchor='mm')
    if 'reg' in band:
        r = band['reg']
        d.text((LEFT - 490, yc), band['name'], font=F_REG, fill=colour, anchor='lm')
        d.text((LEFT - 380, yc), f'{word(v_in, r):08x}', font=F_HEX, fill=colour, anchor='lm')
        d.text((X_END + 90, yc), f'{word(v_out, r):08x}', font=F_HEX, fill=colour, anchor='lm')
        d.text((X_END + 240, yc), OUT_NAME[r], font=F_REG, fill=colour, anchor='lm')
        for w in band['wires']:
            d.text((LEFT - 54, wire_y(w)), str(w - 32 * r), font=F_BIT, fill=MUTED, anchor='rm')
            d.text((X_END + 54, wire_y(w)), str(w - 32 * r), font=F_BIT, fill=MUTED, anchor='lm')
        d.line([LEFT - 75, TOP + band['y0'] * ROW + 3, LEFT - 75, TOP + band['y1'] * ROW - 3], fill='#D5DBE2', width=2)
    else:
        d.text((LEFT - 490, yc), 'carry', font=F_HEX, fill=colour, anchor='lm')
        d.text((LEFT - 380, yc), '0', font=F_HEX, fill=colour, anchor='lm')
        d.text((X_END + 90, yc), '0', font=F_HEX, fill=colour, anchor='lm')
        d.text((X_END + 240, yc), '0', font=F_REG, fill=colour, anchor='lm')
d.text((LEFT - 380, TOP - 40), 'round 1 input', font=F_PART, fill=MUTED, anchor='ls')
d.text((X_END + 90, TOP - 40), 'output', font=F_PART, fill=MUTED, anchor='ls')

# Step and phase headers.
STEP_TITLE = ['h ⊞ Σ₁(e)', 'h ⊞ Ch(e,f,g)', 'h ⊞ K₀', 'h ⊞ W₀   (h = T₁)', 'd ⊞ h   (d = e′)', 'h ⊞ Σ₀(a)',
              'h ⊞ Maj(a,b,c)   (h = a′)']
PART_TITLE = {'compute': 'compute into s', 'add': 'add', 'uncompute': 'uncompute s'}
for s in steps:
    n, y = s['step'], TOP - 210
    count = C['counts'][n - 1]
    d.line([s['x0'], y + 26, s['x1'] - 1, y + 26], fill=INK, width=3)
    text(d, (s['x0'], y), f'{n}  {STEP_TITLE[n - 1]}', F_STEP, INK)
    d.text((s['x0'], y + 60), f"{count['cnot']} CNOT · {count['toffoli']} Toffoli", font=F_PART, fill=MUTED, anchor='ls')
for p in phases:
    y = TOP - 70
    d.line([p['x0'], y + 10, p['x1'] - 1, y + 10], fill=PART_COLOUR[p['part']], width=3)
    d.text((p['x0'], y), PART_TITLE[p['part']], font=F_PART, fill=PART_COLOUR[p['part']], anchor='ls')

# Layer ruler: a tick every 10 layers, a number every 100.
y = y_bot + 24
d.line([layer_x[0], y, X_END, y], fill=MUTED, width=1)
for l, xl in enumerate(layer_x + [X_END]):
    if l % 10 == 0 or l == C['depth']:
        numbered = l % 100 == 0 or l == C['depth']
        d.line([xl, y, xl, y + (16 if numbered else 7)], fill=MUTED, width=1)
        if numbered:
            d.text((xl, y + 22), str(l), font=F_RULE, fill=MUTED, anchor='mt')
d.text((layer_x[0] - 30, y + 22), 'layer', font=F_RULE, fill=MUTED, anchor='rt')

# Title and legend.
n_gates = len(C['gates'])
n_cnot = sum(len(g['c']) == 1 for g in C['gates'])
d.text((60, 110), 'SHA-256 round 1', font=F_TITLE, fill=INK, anchor='ls')
d.text((60, 165), f"{n_gates} gates ({n_cnot} CNOT, {n_gates - n_cnot} Toffoli) · {NW} wires · {C['depth']} layers · "
       f"round 1 (t = 0) of the message \"{MESSAGE}\", K₀ = {C['K0']:08x}, W₀ = {C['W0']:08x}", font=F_SUB,
       fill=MUTED, anchor='ls')
text(d, (60, 215), 'Every ⊞ is a Cuccaro ripple-carry adder; shaded columns are one layer of 32 gates acting at once. '
     'Right of the last gate, step 8 renames the wires.', F_SUB, MUTED)
LZ = 27  # legend symbols, larger than in the circuit
x, y = 60, 300
for kind, label in [('dot', 'control'), ('target', 'target (XOR)')]:
    tile, mask = sprite(kind, INK, LZ, unit=LZ - 1)
    img.paste(tile, (x, y - LZ // 2), mask)
    d.text((x + LZ + 12, y), label, font=F_PART, fill=INK, anchor='lm')
    x += LZ + 12 + round(F_PART.getlength(label)) + 50
x += 30
for part, colour in PART_COLOUR.items():
    d.rectangle([x, y - 3, x + 40, y + 2], fill=colour)
    d.text((x + 52, y), part, font=F_PART, fill=colour, anchor='lm')
    x += 52 + F_PART.getlength(part) + 50

# 256 colours without dithering look the same as RGB here, and the file is a third smaller.
img.quantize(colors=256, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE).save(OUT, optimize=True)
print(f'{OUT}: {W_IMG} x {H_IMG} px')
