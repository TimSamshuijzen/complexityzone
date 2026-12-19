"""Build the 50-tuple bridge, audit its dependencies and optionally replay its proofs."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
PACKAGES = ROOT / ".lake/packages"
FORK = "ff4fbdcd13d9eeeba06ede80593974531dfe34b6"
BV = "afbcbb5959ad22f86ede6b3a53d5d396142fd32b"
TARGETS = [
    "BombieriVinogradov.PrimeCountingConversion.weighted_to_prime_counting",
    "bombieriVinogradov",
    "PrimeGaps.existsEpsCert50",
    "Gaps246.thm_dhl",
    "frequently_prime_gap_le_246",
    "prime_gap_le_246",
    "nth_prime_gap_le_246",
    "BitstringSieve.windowSupply_iff",
    "TupleGaps.admissible_iff",
    "TupleGaps.admissible_subset",
    "TupleGaps.nu_dilate_le",
    "TupleGaps.admissible_dilate",
    "TupleGaps.ordered_fifty",
    "TupleGaps.fifty",
    "TupleGaps.two_primes",
    "TupleGaps.fixed_pair_of_two",
    "TupleGaps.translate_pair",
    "TupleGaps.dilated_fifty",
    "TupleGaps.half_difference",
    "TupleGaps.gap_of_dilated_pair",
    "TupleGaps.some_pair",
    "TupleGaps.some_pair_windows",
    "TupleGaps.multiple_gap",
    "TupleGaps.some_gap",
    "TupleGaps.some_gap_windows",
    "TupleGaps.recurringGaps_eq_windows",
    "TupleGaps.count_of_multiples",
    "TupleGaps.density_of_count",
    "TupleGaps.gap_count",
    "TupleGaps.positive_density",
    "TupleGaps.window_density",
]


def run(*args, **kwargs):
    print("+", *args, flush=True)
    return subprocess.run(args, check=True, **kwargs)


def revisions(root):
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    return {p["name"]: p["rev"] for p in manifest["packages"]}


def pins():
    expected = revisions(PACKAGES / "PrimeGapsLib")
    if expected.get("BombieriVinogradov") != BV:
        raise SystemExit("Unexpected Bombieri–Vinogradov revision")
    expected["PrimeGapsLib"] = FORK
    if revisions(ROOT) != expected:
        raise SystemExit("The inherited packages differ from the pinned fork")
    for name, rev in expected.items():
        path = PACKAGES / name
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True)
        if actual.strip() != rev:
            raise SystemExit(f"Unexpected revision for {name}")
        run("git", "-C", path, "diff", "--exit-code", "HEAD", "--")
        extra = subprocess.check_output(
            ["git", "ls-files", "--others", "--exclude-standard", "--", "*.lean"],
            cwd=path, text=True)
        if extra:
            raise SystemExit(f"Untracked Lean sources in {name}: {extra}")
    print(f"Checked {len(expected)} pinned checkouts", flush=True)


def replay(exporter, nanoda):
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / "gaps.ndjson"
        config = Path(tmp) / "nanoda.json"
        with proof.open("wb") as stream:
            run("lake", "env", exporter, "TupleGaps", "--", *TARGETS, stdout=stream)
        config.write_text(json.dumps({
            "export_file_path": str(proof),
            "num_threads": 3,
            "stack_size_bytes": 67108864,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": TARGETS,
            "pp_to_stdout": True,
            "pp_options": {"proofs": False},
            "print_success_message": True,
        }), encoding="utf-8")
        result = run(nanoda, config, stdout=subprocess.PIPE, encoding="utf-8")
        print(result.stdout)
        if not re.search(r"^Checked [1-9][0-9]* declarations with no errors$", result.stdout, re.M):
            raise SystemExit("External checker did not confirm a successful replay")
        for name in TARGETS:
            if not re.search(r"^theorem " + re.escape(name) + r"\s", result.stdout, re.M):
                raise SystemExit(f"Missing theorem in external checker output: {name}")
        print(f"Verified the presence of all {len(TARGETS)} replay targets")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", nargs=2, metavar=("LEAN4EXPORT", "NANODA_BIN"),
                        type=Path, help="paths to the independent replay tools")
    args = parser.parse_args()
    binaries = [p.resolve(strict=True) for p in args.replay] if args.replay else []
    os.chdir(ROOT)
    run("lake", "build", "TupleGaps")
    pins()
    run("lake", "env", "lean", "Audit.lean")
    if binaries:
        replay(*binaries)


if __name__ == "__main__":
    main()
