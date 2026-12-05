# The Implicit Information Hypothesis

`implicit-information-hypothesis.pdf` is generated from `implicit-information-hypothesis.tex`. Edit the `.tex` file,
then regenerate the PDF. Never edit the PDF directly.

The text is the article as published on
[Medium](https://timsamshuijzen.medium.com/the-implicit-information-hypothesis-5768341a68e3) on 17 September 2021,
revised:

- typos and slips of grammar corrected;
- the explicit circuit built from reversible gates (Chapter 2);
- two rules added for which instances of implicit information are phenomena: a transformation may lose information
  but not add any, and its output follows an implicit law (Chapter 3);
- the consciousness step marked as an identification;
- the passages on the second law of thermodynamics, Landauer's principle and quantum states made precise;
- Dennett's real patterns and Game of Life (Chapter 3), and a comparison with Tegmark's Mathematical Universe
  Hypothesis (end of Chapter 3) added;
- free will is now real at the level of implicit information, following Dennett, instead of an illusion (Chapter 4);
- an abstract on the title page, and a paragraph on what would show the hypothesis to be false (end of Chapter 3);
- the Sagan quote corrected ("cosmos", not "universe"), and a References list added.

The four photographs of the original are replaced by TikZ illustrations, one at the start of each chapter, each
with a caption.

The revised text, illustrations and captions were republished on Medium on 5 December 2026; keep the two in step.

`index.html` is the essay's page on complexity.zone: it shows the PDF and links to Medium. Its panel on the home page
(`src/index.html`) uses `implicit-information-hypothesis.png`, illustration 3 at 600 pixels wide.

## Requirements

- [Node.js](https://nodejs.org/) (runs the build script).
- [Tectonic](https://tectonic-typesetting.github.io/), a self-contained XeLaTeX engine. The build script looks for it in
  this order:

  1. the path in the `TECTONIC` environment variable;
  2. `tectonic` on the `PATH`;
  3. `%LOCALAPPDATA%\Programs\tectonic\tectonic.exe` (Windows).

No other TeX installation or font installation is needed. On its first run, Tectonic downloads the LaTeX packages and
fonts it needs and caches them.

## Regenerate the PDF

From the repository root:

```bash
npm run build:pdf:implicit-information-hypothesis
```

This runs `tools/build-pdf.mjs`, which builds every `.tex` file in this folder and writes each PDF next to its source.
The message `Fontconfig error: Cannot load default config file` is harmless on Windows.

## The illustrations

- The LED matrices are drawn by `\ledgrid` (LEDs on where a pgfmath condition holds, or at random) and `\ledbitmap`
  (pixel art, written in the preamble as rows of `X` and `.`).
- Each chapter starts with `\illustration{<height>}`, the `tikzpicture`, `\figcaption{<caption>}` and
  `\chapter{<number>}{<title>}`. The illustration, its caption and the heading stay together; if they do not fit with
  a few lines of text, they move to the next page.
- After editing, look through the whole PDF: changed text or illustrations can move the page breaks.
