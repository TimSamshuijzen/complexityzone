# The Reversible Rounds of SHA-256

`the-reversible-rounds-of-SHA-256.pdf` is generated from `the-reversible-rounds-of-SHA-256.tex`. Edit the `.tex` file,
then regenerate the PDF. Never edit the PDF directly.

## Requirements

- [Node.js](https://nodejs.org/) (runs the build script).
- [Tectonic](https://tectonic-typesetting.github.io/), a self-contained XeLaTeX engine. The build script looks for it in
  this order:

  1. the path in the `TECTONIC` environment variable;
  2. `tectonic` on the `PATH`;
  3. `%LOCALAPPDATA%\Programs\tectonic\tectonic.exe` (Windows).

  On Windows, download `tectonic-<version>-x86_64-pc-windows-msvc.zip` from the
  [Tectonic releases](https://github.com/tectonic-typesetting/tectonic/releases) and extract `tectonic.exe` into
  `%LOCALAPPDATA%\Programs\tectonic\`.

No other TeX installation or font installation is needed. On its first run, Tectonic downloads the LaTeX packages and
fonts it needs (this takes a few minutes) and caches them. Later builds take a few seconds.

## Regenerate the PDF

From the repository root:

```bash
npm run build:pdf
```

This runs `tools/build-pdf.mjs`, which builds every `.tex` file in this folder and writes each PDF next to its source,
overwriting `the-reversible-rounds-of-SHA-256.pdf`.

To build one file, pass its path:

```bash
npm run build:pdf -- src/reversible-sha-256/the-reversible-rounds-of-SHA-256.tex
```

Or call Tectonic directly:

```bash
tectonic --outdir src/reversible-sha-256 src/reversible-sha-256/the-reversible-rounds-of-SHA-256.tex
```

The message `Fontconfig error: Cannot load default config file` is harmless on Windows.

## After editing

- Look through the whole PDF. Pages are broken by hand with `\newpage`, so added or removed text can leave a nearly empty
  page or push a callout box onto the next page.
- Check the output for `Overfull \hbox` or `Underfull \hbox` warnings. They point to lines that stick out or are
  stretched.
- Equations are numbered continuously with a section prefix (1.7, 2.8, …, 4.17). Refer to them with `\eqref{...}` and
  to sections with `\S\ref{...}`, so the numbers stay correct.
- Everything in `src/` is published by the site's deploy workflow, including this folder's `.tex` source and `tools/`.

## Circuit image

`sha-256-round-0.png` draws the gate-level round of `sha-256-round-trip.html`: 2340 CNOT and Toffoli gates on 353
wires, one column per gate, with the values of round 0 of the message `The quick brown fox jumps over the lazy dog`
beside the wires.
`tools/draw-circuit.py` makes it. It runs the app's own `buildBitCircuit()` in Node, so after a change to the app's
circuit, run it again. It also checks that the drawn gates compute the FIPS 180-4 round.

It needs Node.js, Python 3 with [Pillow](https://pypi.org/project/pillow/), and the Windows fonts Segoe UI, Segoe UI
Symbol and Consolas. From the repository root:

```bash
python src/reversible-sha-256/tools/draw-circuit.py
```
