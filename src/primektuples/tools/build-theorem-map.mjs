// Scans the Lean sources of ../lean and writes a snapshot of every module and what it imports
// (builds on), of every declaration, and of which declarations each proof cites, into
// ../theorems.html, between the markers of <script id="theorem-data">.
//
//   node src/primektuples/tools/build-theorem-map.mjs
//
// The fronts, landmarks and open statements are curated in fronts.mjs, next to this file;
// the module headers, study notes and git dates come from its snapshot(). Needs Node and git.
//
// The citations are read from the source text, not from Lean: an identifier counts as a
// citation when it resolves, by Lean's rules for namespaces, `open` and generalized field
// notation, to a declaration that is visible at that point (declared earlier in the same file
// or in an imported module). Local names (binders, `have`, `obtain`, ...) shadow declarations,
// as in Lean. Citations made only by automation (a `simp` set, instance search) are not seen.

import { readFileSync, writeFileSync, readdirSync } from "node:fs";
import { dirname, join, posix } from "node:path";
import { fileURLToPath } from "node:url";
import { REGIONS, FRONTS, LANDMARKS, LADDER, snapshot, assignFronts } from "./fronts.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const LEAN = join(here, "..", "lean");
const PAGE = join(here, "..", "theorems.html");
const read = (p) => readFileSync(p, "utf8").replace(/\r\n/g, "\n");

// ------------------------------------------------------------------ fronts
const facts = snapshot();
const moduleNode = new Map(assignFronts(facts).map((n) => [n.id, n]));

// ------------------------------------------------------------------ Lean sources
const PKGS = [
  ["BitstringSieve", join(LEAN, "BitstringSieve"), "lean/BitstringSieve/"],
  ["TupleTransfer", join(LEAN, "transfer", "TupleTransfer"), "lean/transfer/TupleTransfer/"],
  // The Chen package. Its other import, the Chen's theorem library, is fetched by lake and not drawn.
  ["ChenPairs", join(LEAN, "chen", "ChenPairs"), "lean/chen/ChenPairs/"],
  // The explicit cutoff: a second library of the Chen package, on the transfer's own definitions.
  ["ExplicitCutoff", join(LEAN, "chen", "ExplicitCutoff"), "lean/chen/ExplicitCutoff/"],
  // Hardy–Littlewood for almost all gaps: a third library of the Chen package. Its folder Vaughan,
  // a port of four modules of cslib-frontier, is not read and so not drawn.
  ["MeanSquare", join(LEAN, "chen", "MeanSquare"), "lean/chen/MeanSquare/"],
  // The 50-tuple package. Its other import, PrimeGapsLib, is fetched by lake and not drawn.
  ["TupleGaps", join(LEAN, "gaps", "TupleGaps"), "lean/gaps/TupleGaps/"],
  // The power-range package. Its root file PowerRange.lean states the final theorems, so it is
  // read too, as the module "PowerRange" (the fourth entry). Its other import, the proof of the
  // Riemann hypothesis for Dirichlet L-functions in grh-port, is fetched by lake and not drawn.
  ["PowerRange", join(LEAN, "power", "PowerRange"), "lean/power/PowerRange/", true],
  // Its second library. AP/Progression.lean, a port of one file of goldbach-proofs, is not drawn.
  ["AP", join(LEAN, "power", "AP"), "lean/power/AP/"],
  // Imported by the transfer; only the declarations that the project cites are kept.
  ["Multisets", join(LEAN, "..", "..", "multisets", "lean", "Multisets"), "../multisets/lean/Multisets/"],
];
const EXTERNAL = new Set(["Multisets"]);

// Comments and string literals become spaces (newlines and offsets stay). Docstrings are kept apart.
function blank(src) {
  const out = src.split("");
  const docs = [];
  let i = 0;
  const wipe = (s, e) => {
    for (let k = s; k < e; k++) if (out[k] !== "\n") out[k] = " ";
  };
  while (i < src.length) {
    if (src.startsWith("/-", i)) {
      const s = i;
      let depth = 0;
      while (i < src.length) {
        if (src.startsWith("/-", i)) {
          depth++;
          i += 2;
        } else if (src.startsWith("-/", i)) {
          depth--;
          i += 2;
          if (!depth) break;
        } else i++;
      }
      if (src.startsWith("/--", s)) docs.push([s, i, src.slice(s + 3, i - 2)]);
      wipe(s, i);
    } else if (src.startsWith("--", i)) {
      const s = i;
      while (i < src.length && src[i] !== "\n") i++;
      wipe(s, i);
    } else if (src[i] === '"') {
      const s = i++;
      while (i < src.length && src[i] !== '"' && src[i] !== "\n") i += src[i] === "\\" ? 2 : 1;
      wipe(s, ++i);
    } else i++;
  }
  return { code: out.join(""), docs };
}

const KW = "theorem|lemma|def|abbrev|structure|class|instance|inductive|example|opaque|axiom";
const DECL = new RegExp(
  `((?:@\\[[^\\]\\n]*\\][ \\t\\n]*)*)((?:(?:private|protected|noncomputable|nonrec|partial|unsafe)[ \\t]+)*)(${KW})\\b[ \\t]*([^\\s:({\\[⦃]*)`,
  "y",
);
const STARTER =
  /^(@\[|private\b|protected\b|noncomputable\b|nonrec\b|partial\b|unsafe\b|theorem\b|lemma\b|def\b|abbrev\b|structure\b|class\b|instance\b|inductive\b|example\b|opaque\b|axiom\b|namespace\b|end\b|section\b|open\b|variable\b|universe\b|set_option\b|attribute\b|#|run_cmd\b|macro\b|syntax\b|notation\b|infix|local\b|scoped\b|mutual\b|omit\b|include\b|import\b|elab\b|deriving\b|initialize\b)/;
// Identifiers, with the dot before them when they follow an expression (generalized field notation).
const ID_START = "A-Za-z_α-ωΑ-Ωϕϑϖϱϵℓ";
const ID_REST = "\\w'!?₀-₉ₐ-ₜα-ωΑ-Ωϕᵢᵣ";
const IDENT = new RegExp(`(?<![${ID_REST}ℕℝℤℚℂ])(\\.?)([${ID_START}][${ID_REST}]*(?:\\.(?:[${ID_START}][${ID_REST}]*|[0-9]+))*)`, "g");
const KEYWORDS = new Set(
  "fun by have show from at with then else if let in do match return this calc suffices obtain intro intros rintro exact refine apply use simp rw rfl at only using generalizing termination_by decreasing_by where".split(
    " ",
  ),
);

const modules = new Map();
for (const [pkg, folder, url, root] of PKGS) {
  const files = readdirSync(folder)
    .filter((f) => f.endsWith(".lean"))
    .sort()
    .map((f) => [pkg + "." + f.slice(0, -5), join(folder, f), url + f]);
  if (root) files.push([pkg, folder + ".lean", url.slice(0, -1) + ".lean"]);
  for (const [id, path, link] of files) {
    if (id === "BitstringSieve.Audit" || id === "AP.Progression") continue;
    const src = read(path);
    modules.set(id, { id, pkg, url: link, src, imports: [...src.matchAll(/^import\s+(\S+)/gm)].map((m) => m[1]) });
  }
}
const closure = new Map();
const close = (id) => {
  if (closure.has(id)) return closure.get(id);
  const s = new Set();
  closure.set(id, s);
  for (const i of modules.get(id)?.imports || [])
    if (modules.has(i)) {
      s.add(i);
      for (const j of close(i)) s.add(j);
    }
  return s;
};
for (const id of modules.keys()) close(id);

// Names bound by binder groups `(a b : T)`, `{a : T}`, `⦃a : T⦄`, `[inst : C]`.
const binderNames = (text) =>
  [...text.matchAll(/[({⦃[]\s*([^(){}⦃⦄[\]:=]+?)\s*:(?!=)/g)].flatMap((m) =>
    m[1].split(/\s+/).filter((x) => /^[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*$/.test(x)),
  );
// The binders of a declaration header: the names in the bracket groups before the type's colon.
function headerBinders(text) {
  const out = [];
  let depth = 0,
    group = null;
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if ("([{⦃⟨".includes(ch)) {
      if (depth === 0) group = { start: i + 1, names: null };
      depth++;
    } else if (")]}⦄⟩".includes(ch)) {
      depth--;
      if (depth === 0) group = null;
    } else if (depth === 1 && group && group.names === null && ch === ":" && text[i + 1] !== "=") {
      group.names = text.slice(group.start, i);
      out.push(...group.names.split(/\s+/).filter((x) => /^[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*$/.test(x)));
    } else if (depth === 0 && ch === ":" && text[i + 1] !== "=") break;
  }
  return out;
}
// Names a proof or a statement introduces: fun, intro, ∀, ∃, have, let, obtain, rintro, `with x hx`,
// match arms. Type ascriptions `(t : T)` bind nothing.
function localNames(text) {
  const out = new Set();
  const take = (s) => {
    for (const m of s.matchAll(/[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*/g)) out.add(m[0]);
  };
  for (const m of text.matchAll(/(?:\bfun\b|λ|∀ᶠ?|∃ᶠ?!?|∑|∏|⋃|⋂)\s*([^,:=⟩→↦⇒|]*?)\s*(?:=>|↦|,|:|∈|\|)/g)) take(m[1].replace(/\bin\b.*/, ""));
  for (const m of text.matchAll(/\b(?:have|let|set|haveI|letI|obtain|choose|generalize|replace|intro|intros|rintro)\b[ \t]*([^:=\n]*?)[ \t]*(?::=|:|←|$|\busing\b|\bwith\b)/gm)) take(m[1]);
  for (const m of text.matchAll(/\bwith[ \t]+([^\n:=]*)/g)) take(m[1]);
  for (const m of text.matchAll(/\|[ \t]*(?:\.?[a-z_]\w*[ \t]+)?([^|=\n]*?)[ \t]*=>/g)) take(m[1]);
  return out;
}

// ------------------------------------------------------------------ declarations
const decls = [];
const byName = new Map();
const bySuffix = new Map();
const addDecl = (d) => {
  decls.push(d);
  if (!d.name) return;
  if (!byName.has(d.name)) byName.set(d.name, []);
  byName.get(d.name).push(d);
  const last = d.name.split(".").pop();
  if (!bySuffix.has(last)) bySuffix.set(last, []);
  bySuffix.get(last).push(d);
};

for (const m of modules.values()) {
  const { code, docs } = blank(m.src);
  m.code = code;
  const lines = code.split("\n");
  const offsets = [];
  {
    let o = 0;
    for (const l of lines) {
      offsets.push(o);
      o += l.length + 1;
    }
  }
  m.varNames = new Set();
  m.varHints = new Set();
  const scopes = [];
  let topOpens = [];
  let pendingOpens = [];
  let cur = null;
  const finish = (li) => {
    if (!cur) return;
    let e = li - 1;
    while (e > cur.line - 1 && !lines[e].trim()) e--;
    cur.endLine = e + 1;
    cur.end = offsets[e] + lines[e].length;
    cur = null;
  };
  for (let li = 0; li < lines.length; li++) {
    const line = lines[li];
    if (!line.trim() || /^\s/.test(line) || !STARTER.test(line)) continue;
    let mm;
    if ((mm = line.match(/^namespace\s+(\S+)/))) {
      finish(li);
      scopes.push({ ns: mm[1], opens: [] });
    } else if ((mm = line.match(/^(?:noncomputable\s+)?section\b/))) {
      finish(li);
      scopes.push({ ns: null, opens: [] });
    } else if (/^end\b/.test(line)) {
      finish(li);
      scopes.pop();
    } else if (/^open\b/.test(line)) {
      finish(li);
      // an `open` may continue on indented lines
      let e = li + 1;
      while (e < lines.length && /^\s+\S/.test(lines[e])) e++;
      mm = lines.slice(li, e).join(" ").match(/^open\s+(?:scoped\s+)?(.*?)(\s+in)?\s*$/);
      li = e - 1;
      const names = mm[1].split(/\s+/).filter((x) => x && !/^[(\[]/.test(x));
      if (mm[2]) pendingOpens = names;
      else (scopes.length ? scopes[scopes.length - 1].opens : topOpens).push(...names);
    } else if (/^variable\b/.test(line)) {
      finish(li);
      let e = li + 1;
      while (e < lines.length && /^\s+\S/.test(lines[e])) e++;
      const text = lines.slice(li, e).join("\n");
      binderNames(text).forEach((x) => m.varNames.add(x));
      for (const t of text.matchAll(IDENT)) m.varHints.add(t[2].split(".").pop());
    } else if (/^set_option\b.*\bin\s*$/.test(line)) {
      finish(li);
    } else {
      DECL.lastIndex = offsets[li];
      const dm = DECL.exec(code);
      finish(li);
      if (!dm) continue;
      const kind = dm[3] === "lemma" ? "theorem" : dm[3];
      const short = dm[4];
      const ns = scopes
        .filter((s) => s.ns)
        .map((s) => s.ns)
        .join(".");
      let name = null;
      if (short && kind !== "example" && !(kind === "instance" && !/^[A-Za-z_]/.test(short))) name = short.startsWith("_root_.") ? short.slice(7) : ns ? ns + "." + short : short;
      const start = offsets[li];
      const doc = docs.find(([, e]) => e <= start && /^\s*((set_option|open)[^\n]*\bin\s*)*$/.test(m.src.slice(e, start)));
      cur = {
        name,
        kind,
        module: m.id,
        line: li + 1,
        start,
        headEnd: DECL.lastIndex,
        ns,
        opens: [...topOpens, ...scopes.flatMap((s) => s.opens), ...pendingOpens],
        doc: doc ? doc[2].replace(/\s+/g, " ").trim() : "",
        priv: /\bprivate\b/.test(dm[2]),
        attrs: dm[1].replace(/\s+/g, " ").trim(),
      };
      pendingOpens = [];
      addDecl(cur);
    }
  }
  finish(lines.length);
}

// Fields of structures and classes resolve to the structure.
for (const d of decls.filter((d) => (d.kind === "structure" || d.kind === "class") && d.name)) {
  const body = modules.get(d.module).code.slice(d.start, d.end);
  const w = body.match(/\bwhere\b/);
  if (!w) continue;
  for (const fm of body.slice(w.index + 5).matchAll(/^ {2}\(?([A-Za-z_α-ω][\w'₀-₉]*)\s*(?=[:({[]|$)/gm)) {
    addDecl({ name: d.name + "." + fm[1], kind: "field", module: d.module, line: d.line, start: d.start, ns: d.ns, parent: d });
  }
  addDecl({ name: d.name + ".mk", kind: "field", module: d.module, line: d.line, start: d.start, ns: d.ns, parent: d });
}

// ------------------------------------------------------------------ citations
const visible = (d, user) =>
  d.module === user.module ? d.start < user.start || (d.kind === "field" && d.start <= user.start) : !d.priv && closure.get(user.module).has(d.module);
const prefixes = (ns) => {
  const parts = ns ? ns.split(".") : [];
  const out = [];
  for (let k = parts.length; k >= 0; k--) out.push(parts.slice(0, k).join("."));
  return out;
};
const lookup = (full, user) => (byName.get(full) || []).find((d) => d !== user && visible(d, user)) || null;
const shared = (a, b) => {
  const x = (a || "").split("."),
    y = (b || "").split(".");
  let k = 0;
  while (k < x.length && k < y.length && x[k] === y[k]) k++;
  return k;
};
function resolve(tok, afterDot, user, hints) {
  if (!afterDot) {
    // As in Lean, the longest prefix that names a declaration wins; the rest is field access
    // (`foo.mp`, `foo.le.trans`).
    const parts = tok.split(".");
    for (let k = parts.length; k >= 1; k--) {
      const sub = parts.slice(0, k).join(".");
      for (const p of prefixes(user.ns)) {
        const r = lookup(p ? p + "." + sub : sub, user);
        if (r) return r;
      }
      for (const o of user.opens)
        for (const p of prefixes(user.ns)) {
          const r = lookup((p ? p + "." : "") + o + "." + sub, user);
          if (r) return r;
        }
    }
  }
  // Generalized field notation x.foo (or (…).foo): T.foo, where T, the head of the type of x,
  // must be named in the declaration or in the module's `variable` lines.
  const parts = tok.split(".");
  const rest = afterDot ? parts : parts.slice(1);
  if (!rest.length || /^[0-9]+$/.test(rest[rest.length - 1])) return null;
  const tail = "." + rest.join(".");
  const cands = (bySuffix.get(rest[rest.length - 1]) || []).filter(
    (d) => d !== user && d.name.endsWith(tail) && visible(d, user) && hints.has(d.name.slice(0, -tail.length).split(".").pop()),
  );
  if (cands.length < 2) return cands[0] || null;
  const score = (d) => (d.module === user.module ? 100 : 0) + shared(d.ns, user.ns);
  cands.sort((x, y) => score(y) - score(x));
  return score(cands[0]) > score(cands[1]) ? cands[0] : null;
}

for (const d of decls) {
  if (d.kind === "field" || !d.name) continue;
  const mod = modules.get(d.module);

  // The statement: from the declaration to the first `:=` (or `where`, `|`) outside brackets.
  let depth = 0,
    cut = d.end;
  for (let i = d.headEnd; i < d.end; i++) {
    const ch = mod.code[i];
    if ("([{⟨⦃".includes(ch)) depth++;
    else if (")]}⟩⦄".includes(ch)) depth--;
    else if (!depth && (mod.code.startsWith(":=", i) || /^\swhere\b/.test(mod.code.slice(i, i + 7)) || /^\n\s*\|/.test(mod.code.slice(i, i + 30)))) {
      cut = i;
      break;
    }
  }
  d.stmt = mod.src.slice(d.start, cut).replace(/\s+$/, "");
  // Where the type begins: after the first ':' outside brackets.
  depth = 0;
  d.typeAt = d.stmt.length;
  for (let i = d.headEnd - d.start; i < d.stmt.length; i++) {
    const ch = d.stmt[i];
    if ("([{⟨⦃".includes(ch)) depth++;
    else if (")]}⟩⦄".includes(ch)) depth--;
    else if (!depth && ch === ":" && d.stmt[i + 1] !== "=") {
      d.typeAt = i + 1;
      break;
    }
  }

  const text = mod.code.slice(d.headEnd, d.end);
  const hints = new Set([...mod.varHints, ...[...text.matchAll(IDENT)].map((t) => t[2].split(".").pop())]);
  const locals = new Set([...mod.varNames, ...headerBinders(mod.code.slice(d.headEnd, cut)), ...localNames(text)]);
  const deps = new Set();
  for (const t of text.matchAll(IDENT)) {
    const tok = t[2];
    const head = tok.split(".")[0];
    if (!t[1] && (KEYWORDS.has(tok) || locals.has(head))) {
      // a local name; x.foo may still be field notation on it
      if (!tok.includes(".")) continue;
      const r = resolve(tok.slice(head.length + 1), true, d, hints);
      if (r) deps.add(r.kind === "field" ? r.parent : r);
      continue;
    }
    const r = resolve(tok, t[1] === ".", d, hints);
    if (r) deps.add(r.kind === "field" ? r.parent : r);
  }
  deps.delete(d);
  d.deps = [...deps];
}

// ------------------------------------------------------------------ output
// Project declarations, and the external ones that a project declaration cites.
const internal = decls.filter((d) => d.name && d.kind !== "field" && !EXTERNAL.has(modules.get(d.module).pkg));
const cited = new Set(internal.flatMap((d) => d.deps));
const keep = [...internal, ...decls.filter((d) => d.name && d.kind !== "field" && EXTERNAL.has(modules.get(d.module).pkg) && cited.has(d))];
const index = new Map(keep.map((d, i) => [d, i]));
const usedModules = [...new Set(keep.map((d) => d.module))];
const moduleIndex = new Map(usedModules.map((id, i) => [id, i]));
const KIND = { theorem: "t", def: "d", abbrev: "d", opaque: "d", structure: "s", class: "s", inductive: "s", instance: "i", axiom: "x" };

const data = {
  generated: new Date().toISOString(),
  commit: facts.commit,
  commitDate: facts.commitDate,
  regions: REGIONS,
  fronts: FRONTS.map((f) => ({ id: f.id, region: f.region, name: f.name, short: f.short, color: f.color, blurb: f.blurb })),
  modules: usedModules.map((id) => {
    const n = moduleNode.get(id);
    const m = modules.get(id);
    const o = {
      id,
      url: m.url,
      front: n ? n.front.id : null,
      note: n && n.note ? [n.note.id, n.note.title] : null,
      added: n ? n.m.added : null,
      state: n ? n.m.state : "",
      lines: m.src.split("\n").length,
      // What the module builds on: the project modules it imports (indices into this list),
      // and the imported project modules that have no declaration here (by name).
      imports: m.imports.filter((i) => moduleIndex.has(i)).map((i) => moduleIndex.get(i)),
    };
    const other = m.imports.filter((i) => modules.has(i) && !moduleIndex.has(i));
    if (other.length) o.importsOther = other;
    if (n && n.m.header) o.header = n.m.header;
    return o;
  }),
  decls: keep.map((d) => {
    const o = { n: d.name, k: KIND[d.kind] || "d", m: moduleIndex.get(d.module), l: d.line, e: d.endLine, s: d.stmt, c: d.typeAt };
    if (d.doc) o.d = d.doc;
    if (d.priv) o.p = 1;
    if (d.attrs) o.a = d.attrs;
    if (!EXTERNAL.has(modules.get(d.module).pkg)) {
      const u = d.deps.filter((x) => index.has(x)).map((x) => index.get(x));
      if (u.length) o.u = u;
    }
    return o;
  }),
  landmarks: LANDMARKS.map(([mod, thm, caption]) => {
    const d = keep.find((x) => x.module === mod && x.kind === "theorem" && x.name.split(".").pop() === thm);
    return d ? [index.get(d), caption] : null;
  }).filter(Boolean),
  ladder: LADDER.map(([name, text, status, short, note]) => {
    const d = keep.find((x) => x.name === "BitstringSieve." + name);
    return d ? [index.get(d), text, status, short, note] : null;
  }).filter(Boolean),
};

const json = JSON.stringify(data).replace(/</g, "\\u003c");
const page = readFileSync(PAGE, "utf8");
const open = '<script id="theorem-data" type="application/json">';
const i = page.indexOf(open);
const j = page.indexOf("</script>", i);
if (i < 0 || j < 0) throw new Error('theorems.html has no <script id="theorem-data"> block');
writeFileSync(PAGE, page.slice(0, i + open.length) + json + page.slice(j));
const thms = keep.filter((d) => d.kind === "theorem" && !EXTERNAL.has(modules.get(d.module).pkg));
const links = thms.reduce((s, d) => s + d.deps.filter((x) => x.kind === "theorem" && index.has(x)).length, 0);
console.log(
  `theorems.html: ${thms.length} theorems, ${keep.length - thms.length} other declarations, ${links} citations between theorems, ` +
    `${(json.length / 1024).toFixed(0)} KB of data`,
);
