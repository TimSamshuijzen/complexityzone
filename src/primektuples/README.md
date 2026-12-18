# The Hardy-Littlewood k-Tuple Conjecture in the Distribution of Numbers Coprime with the Primorial

`TheHardyLittlewoodKTupleConjectureInTheDistributionOfNumbersCoprimeWithThePrimorial.pdf` is generated from the
`.tex` file with the same name and `references.bib`. Edit those files, then regenerate the PDF. Never edit the PDF
directly.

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
fonts it needs and caches them. Later builds take about 30 seconds.

## Regenerate the PDF

From the repository root:

```bash
npm run build:pdf:primektuples
```

This runs `tools/build-pdf.mjs`, which builds every `.tex` file in this folder and writes each PDF next to its source,
overwriting the existing PDF.

Or call Tectonic directly:

```bash
tectonic --outdir src/primektuples src/primektuples/TheHardyLittlewoodKTupleConjectureInTheDistributionOfNumbersCoprimeWithThePrimorial.tex
```

The message `Fontconfig error: Cannot load default config file` is harmless on Windows.

## Keeping the original look

The paper was first typeset with pdfLaTeX and biber. The first lines of the `.tex` file make Tectonic give the same
result:

- `\usepackage[OT1]{fontenc}` and the three `\...default` lines select the Computer Modern fonts of pdfLaTeX. Without
  them, XeTeX uses Latin Modern, and the line breaks change.
- Those fonts have no Unicode characters. Each non-ASCII character in the text needs a `\newunicodechar` line (now: `‘`,
  `’` and `–`). A character without such a line does not show in the PDF. As an alternative, type the LaTeX form:
  `` ` ``, `'`, `--`.
- `backend=bibtex` uses the BibTeX that is built into Tectonic. In `references.bib`, write page ranges without spaces
  (`1--70`).

## After editing

- Look through the whole PDF: added or removed text can move figures and page breaks.
- Everything in `src/` is published by the site's deploy workflow, including this folder's `.tex` source and `tools/`.

## The Lean map

`lean.html` draws the Lean project in `lean/` as a map: one dot per module, placed by import depth and coloured by
line of attack, with the notes, open statements and commit history. Its data is a snapshot inside the page. After the
Lean project changes, regenerate it from the repository root:

```
npm run build:lean-map:primektuples
```

The script needs Node and git. It rewrites only the JSON between `<script id="lean-data" type="application/json">` and
`</script>`. The grouping into fronts and the landmarks are curated in `lean.html` itself; new studies that link to none
of the grouped ones show up under "New studies".

## The theorem map

`theorems.html` draws every theorem of the Lean project as a dot, inside a circle for its module. An arrow joins a
module to each module it builds on, that is, each module its Lean file imports. The layout is force-directed and is
computed in the browser: the arrows pull, all modules push apart, and the modules of a front of the Lean map keep
together. Modules can be dragged. The citations between theorems are a second layer, shown at startup (hide them with
the Citations button or `C`). Select a module to see all it builds on and all that builds on it. Select a theorem to see what its
proof rests on, its longest chain of citations and its proof.

The same npm script regenerates it (`tools/build-theorem-map.mjs`, Node only). The script rewrites only the JSON between
`<script id="theorem-data" type="application/json">` and `</script>`. The builds-on links are the `import` lines. The
citations are read from the source text, not from Lean, so a few can be missing or extra. The fronts come from the code between `[fronts:begin]` and `[fronts:end]`
in `lean.html`: keep those two markers when you edit the curation there.
