# The Riemann zeta sieve

`RiemannZetaSieve.pdf` is generated from `RiemannZetaSieve.tex`. Edit the `.tex` file, then regenerate the PDF. Never
edit the PDF directly.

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
fonts it needs and caches them. Later builds take a few seconds.

## Regenerate the PDF

From the repository root:

```bash
npm run build:pdf:riemannzetasieve
```

This runs `tools/build-pdf.mjs`, which builds every `.tex` file in this folder and writes each PDF next to its source,
overwriting `RiemannZetaSieve.pdf`.

Or call Tectonic directly:

```bash
tectonic --outdir src/riemannzetasieve src/riemannzetasieve/RiemannZetaSieve.tex
```

The message `Fontconfig error: Cannot load default config file` is harmless on Windows. The two `Overfull \hbox`
warnings are for the two wide equations on pages 2 and 5, which were also too wide in the original PDF.

## Keeping the original look

The paper was first typeset with pdfLaTeX (TeX Live 2025). The first lines of the `.tex` file make Tectonic give the
same result:

- `\usepackage[OT1]{fontenc}` and the three `\...default` lines select the Computer Modern fonts of pdfLaTeX. Without
  them, XeTeX uses Latin Modern, and the line breaks change.
- The `\newpage` definition is the one of LaTeX 2025-06-01. Tectonic has an older LaTeX, in which `\newpage` moves up
  by the depth of the last line. The last page is a little too full, so TeX shrinks its vertical spaces, and that
  difference changed how much they shrink. The definition is used only when the LaTeX version is older than
  2025-06-01.
- Those fonts have no Unicode characters. The text is ASCII only now. If you add a non-ASCII character (for example
  `’` or `–`), it does not show in the PDF. Type the LaTeX form (`'`, `--`), or add a line such as
  `\usepackage{newunicodechar}\newunicodechar{–}{\textendash}`.

## After editing

- Look through the whole PDF: added or removed text can move the page breaks.
- Everything in `src/` is published by the site's deploy workflow, including this folder's `.tex` source and `tools/`.

## Lean formalization

`lean/` holds a Lean 4 / Mathlib proof of the paper's statements (no `sorry`). See
[`lean/README.md`](lean/README.md) for what is proved and how to build it. If you change a
statement in the paper, check it against the Lean statements.

`index.html` has two tabs: "paper" (the PDF) and "lean" (the Lean files, with the goals of
every tactic). The "lean" tab reads `lean-info/*.json`, and its link "try it live" opens
`lean-info/playground.lean` (all the Lean files in one file) in the Lean playground,
live.lean-lang.org. After a change to the Lean files, make these files again (see "The web
page" in `lean/README.md`).
