// Scans ../lean (the Lean formalization and its notes) and writes a snapshot of
// its structure into ../lean.html, between the markers of <script id="lean-data">.
//
//   node src/primektuples/tools/build-lean-map.mjs
//
// The snapshot holds facts only: modules, imports, theorem names, notes, the
// README summaries and git dates. The grouping into fronts and all wording
// about the mathematics live in lean.html.

import { execFileSync } from "node:child_process";
import { readFileSync, writeFileSync, readdirSync, existsSync } from "node:fs";
import { dirname, join, posix } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const ROOT = join(here, "..", "lean");
const PAGE = join(here, "..", "lean.html");

const read = (p) => readFileSync(p, "utf8").replace(/\r\n/g, "\n");
const git = (...args) => {
  try {
    return execFileSync("git", args, { cwd: ROOT, encoding: "utf8", maxBuffer: 64 << 20 });
  } catch {
    return "";
  }
};

// ------------------------------------------------------------------ git dates
// Paths are relative to ROOT (forward slashes).
const added = {};
const modified = {};
{
  let date = null;
  const log = git("log", "--reverse", "--name-status", "--relative", "--format=@@%aI", "--", ".");
  for (const line of log.split("\n")) {
    if (line.startsWith("@@")) {
      date = line.slice(2);
      continue;
    }
    if (!line.trim()) continue;
    const parts = line.split("\t");
    const path = parts[parts.length - 1];
    if (/^[ARC]/.test(parts[0]) && !(path in added)) added[path] = date;
    modified[path] = date;
  }
}
// --short (unlike --porcelain) gives paths relative to the current folder.
const status = git("-c", "status.relativePaths=true", "-c", "core.quotePath=false", "status", "--short", "--untracked-files=all", "--", ".")
  .split("\n")
  .filter(Boolean)
  .map((l) => [l.slice(0, 2), l.slice(3).replace(/^"|"$/g, "")]);
const untracked = new Set(status.filter(([s]) => s === "??").map(([, p]) => p));
const dirty = new Set(status.filter(([s]) => s !== "??").map(([, p]) => p));
const head = git("log", "-1", "--format=%h %aI", "--", ".").trim().split(" ");

// ------------------------------------------------------------------ Lean modules
const HYPOTHESES = [
  "HardyLittlewood",
  "InfinitelyManyPrimeTuples",
  "WindowSupply",
  "WindowLowerBound",
  "AverageWindowRatio",
  "WindowRatio",
  "StatisticallyRepresentative",
];
const THM = /^[ \t]*(?:@\[[^\]\n]*\][ \t\n]*)?(?:private[ \t]+|protected[ \t]+)?(?:theorem|lemma)[ \t]+([^\s:({\[]+)/gm;
const NOTE_REF = /([A-Z][A-Z0-9_]+)\.md/g;

// Lean source without comments (line comments and nested block comments, docstrings included).
function stripComments(src) {
  let out = "", depth = 0;
  for (let i = 0; i < src.length; i++) {
    if (src.startsWith("/-", i)) {
      depth++;
      i++;
    } else if (depth && src.startsWith("-/", i)) {
      depth--;
      i++;
    } else if (!depth && src.startsWith("--", i)) {
      while (i < src.length && src[i] !== "\n") i++;
      out += "\n";
    } else if (!depth) out += src[i];
  }
  return out;
}

// The ranges [start, end) of the comments in a Lean source, so that a line
// such as "theorem about ..." inside a docstring is not read as a theorem.
function commentRanges(src) {
  const ranges = [];
  let depth = 0, start = 0;
  for (let i = 0; i < src.length; i++) {
    if (src.startsWith("/-", i)) {
      if (!depth) start = i;
      depth++;
      i++;
    } else if (depth && src.startsWith("-/", i)) {
      depth--;
      i++;
      if (!depth) ranges.push([start, i + 1]);
    } else if (!depth && src.startsWith("--", i)) {
      const s0 = i;
      while (i < src.length && src[i] !== "\n") i++;
      ranges.push([s0, i]);
    }
  }
  return ranges;
}
const inRanges = (ranges, k) => ranges.some(([a, b]) => a <= k && k < b);

const modules = [];
for (const [pkg, base] of [
  ["BitstringSieve", ""],
  ["TupleTransfer", "transfer"],
]) {
  const folder = join(ROOT, base, pkg);
  const files = readdirSync(folder)
    .filter((f) => f.endsWith(".lean"))
    .sort();
  for (const f of files) {
    const rel = posix.join(base, pkg, f);
    const src = read(join(folder, f));
    const id = pkg + "." + f.slice(0, -5);
    const imports = [...src.matchAll(/^import\s+(\S+)/gm)].map((m) => m[1]);
    const header = (src.match(/\/-!([\s\S]*?)-\//) || [, ""])[1].trim();
    const theorems = [];
    const comments = commentRanges(src);
    for (const m of src.matchAll(THM)) {
      if (inRanges(comments, m.index + m[0].search(/theorem|lemma/))) continue;
      const before = src.slice(0, m.index).trimEnd();
      let doc = "";
      if (before.endsWith("-/")) {
        const j = before.lastIndexOf("/--");
        if (j >= 0 && before.indexOf("-/", j) === before.length - 2) {
          doc = before.slice(j + 3, -2).replace(/\s+/g, " ").trim();
        }
      }
      if (doc.length > 220) doc = doc.slice(0, 217).replace(/\s+\S*$/, "") + " …";
      theorems.push(doc ? [m[1], doc] : [m[1]]);
    }
    const defs = [...src.matchAll(/^[ \t]*(?:noncomputable[ \t]+)?(?:private[ \t]+)?(?:def|abbrev|structure)[ \t]+([^\s:({\[]+)/gm)].filter(
      (m) => !inRanges(comments, m.index + m[0].search(/def|abbrev|structure/)),
    ).length;
    const hyps = HYPOTHESES.filter((h) => new RegExp("\\b" + h + "\\b").test(src));
    modules.push({
      id,
      pkg,
      path: rel,
      lines: src.split("\n").length,
      imports,
      header,
      theorems,
      defs,
      hyps,
      notes: [...new Set([...header.matchAll(NOTE_REF)].map((m) => posix.join(base, m[1])))],
      sorry: (stripComments(src).match(/\bsorry\b/g) || []).length,
      added: added[rel] || null,
      modified: modified[rel] || null,
      state: untracked.has(rel) ? "new" : dirty.has(rel) ? "changed" : "",
    });
  }
}

// ------------------------------------------------------------------ notes
const notes = [];
for (const base of ["", "transfer"]) {
  for (const f of readdirSync(join(ROOT, base))
    .filter((f) => f.endsWith(".md"))
    .sort()) {
    const rel = posix.join(base, f);
    const src = read(join(ROOT, rel));
    const title = src.match(/^#\s+(.*)$/m);
    const body = title ? src.slice(title.index + title[0].length) : src;
    const intro = [];
    for (const p of body.split(/\n\s*\n/)) {
      const t = p.trim();
      if (!t) continue;
      if (t.startsWith("#")) break;
      intro.push(t);
    }
    const links = new Set();
    for (const m of src.matchAll(/\]\(([^)#\s]*\.md)(?:#[^)\s]*)?\)/g)) {
      const t = posix.normalize(posix.join(base, m[1]));
      if (!t.startsWith("..")) links.add(t.slice(0, -3));
    }
    const lean = new Set();
    for (const m of src.matchAll(/(BitstringSieve|TupleTransfer)\/([A-Za-z0-9]+)\.lean/g)) lean.add(m[1] + "." + m[2]);
    notes.push({
      id: rel.slice(0, -3),
      path: rel,
      title: title ? title[1].trim() : f,
      intro: intro.slice(0, 3),
      links: [...links],
      lean: [...lean],
      words: src.split(/\s+/).length,
      added: added[rel] || null,
      modified: modified[rel] || null,
      state: untracked.has(rel) ? "new" : dirty.has(rel) ? "changed" : "",
    });
  }
}

// ------------------------------------------------------------------ README summaries
// Every paragraph of the two READMEs that links to a note, keyed by the first note it links,
// with the folder its links are relative to.
const summaries = {};
for (const [file, base] of [
  ["README.md", ""],
  ["transfer/README.md", "transfer"],
]) {
  for (const p of read(join(ROOT, file)).split(/\n\s*\n/)) {
    const t = p.trim();
    if (!t || /^[|#`]/.test(t)) continue;
    const m = t.match(/\]\(([^)#\s]*\.md)(?:#[^)\s]*)?\)/);
    if (!m) continue;
    const target = posix.normalize(posix.join(base, m[1]));
    if (target.startsWith("..")) continue;
    const id = target.slice(0, -3);
    if (id === "README" || id === "transfer/README") continue;
    (summaries[id] ||= []).push([t, base]);
  }
}

// The page shows the README summary of a study; the opening of the note is only a fallback.
for (const note of notes) note.intro = summaries[note.id] ? [] : note.intro.slice(0, 2);

// The "Files" table of the main README: paper section and content per module.
const filesTable = {};
for (const m of read(join(ROOT, "README.md")).matchAll(/^\| `BitstringSieve\/([A-Za-z]+)\.lean` \| ([^|]*) \| ([^|]*) \| ([^|]*) \|$/gm)) {
  filesTable["BitstringSieve." + m[1]] = [m[2].trim(), m[3].trim()];
}

// The result table of the main README.
const result = {};
for (const m of read(join(ROOT, "README.md")).matchAll(/^\| ([^|\n]+?) \| \*{0,2}`?([^|`*\n]+?)`?\*{0,2} \|$/gm)) {
  result[m[1].trim()] = m[2].trim();
}

const checks = existsSync(join(ROOT, "checks")) ? readdirSync(join(ROOT, "checks")).sort() : [];

const data = {
  generated: new Date().toISOString(),
  commit: head[0] || null,
  commitDate: head[1] || null,
  result,
  modules,
  notes,
  summaries,
  filesTable,
  checks,
};

// ------------------------------------------------------------------ write
const json = JSON.stringify(data).replace(/</g, "\\u003c");
const page = readFileSync(PAGE, "utf8");
const open = '<script id="lean-data" type="application/json">';
const a = page.indexOf(open);
const b = page.indexOf("</script>", a);
if (a < 0 || b < 0) throw new Error("lean.html has no <script id=\"lean-data\"> block");
writeFileSync(PAGE, page.slice(0, a + open.length) + json + page.slice(b));
console.log(
  `lean.html: ${modules.length} modules, ${modules.reduce((s, m) => s + m.theorems.length, 0)} theorems, ` +
    `${notes.length} notes, ${untracked.size} uncommitted files, ${(json.length / 1024).toFixed(0)} KB of data`,
);
