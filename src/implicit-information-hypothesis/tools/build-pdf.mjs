// Builds the PDFs of src/implicit-information-hypothesis/ from their LaTeX sources with Tectonic (XeTeX).
// Each PDF is written next to its .tex file.
//
// Tectonic is taken from $TECTONIC, then PATH, then %LOCALAPPDATA%\Programs\tectonic\tectonic.exe.
// Its first run downloads the TeX bundle (packages and fonts); later runs use the local cache.
//
// Usage (from the repository root):
//   npm run build:pdf:implicit-information-hypothesis                    (every .tex file in this folder)
//   npm run build:pdf:implicit-information-hypothesis -- <file.tex>      (only the given files)

import { spawnSync } from "node:child_process";
import { existsSync, readdirSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const paperDirectory = fileURLToPath(new URL("../", import.meta.url));

function findTectonic() {
  if (process.env.TECTONIC) return process.env.TECTONIC;
  if (!spawnSync("tectonic", ["--version"], { stdio: "ignore" }).error) return "tectonic";
  const local = join(process.env.LOCALAPPDATA ?? "", "Programs", "tectonic", "tectonic.exe");
  if (existsSync(local)) return local;
  console.error("Tectonic not found: install it (https://tectonic-typesetting.github.io) or set TECTONIC.");
  process.exit(1);
}

const files =
  process.argv.length > 2
    ? process.argv.slice(2)
    : readdirSync(paperDirectory)
        .filter((name) => name.endsWith(".tex"))
        .map((name) => join(paperDirectory, name));

const tectonic = findTectonic();
let failed = false;

for (const file of files) {
  console.log(`Building ${file}`);
  const result = spawnSync(tectonic, ["--outdir", dirname(file), file], { stdio: "inherit" });
  if (result.status !== 0) {
    console.error(`${file}: Tectonic failed`);
    failed = true;
  }
}

process.exit(failed ? 1 : 0);
