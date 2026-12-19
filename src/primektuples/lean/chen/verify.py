"""Audit the pinned Chen source and optionally replay the shifted proofs in Nanoda."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PACKAGES = ROOT / ".lake/packages"
FORMAL = PACKAGES / "ChenTheorem/formal"
TARGETS = [
    "Chen.chen_twin",
    "Chen.chenCountShift_lower",
    "ChenPairs.shifted",
    "ChenPairs.count_split",
    "ChenPairs.singularSeries_eq",
    "ChenPairs.count_lower",
    "ChenPairs.infinitelyMany",
    "ChenPairs.gap_two",
    "ChenPairs.FactorMoment.factor_bound",
    "ChenPairs.FactorMoment.sum_bound",
    "ChenPairs.Anchored.large_lower",
    "ChenPairs.Anchored.sum_upper",
    "ChenPairs.Anchored.exists_light",
    "ChenPairs.Anchored.with_pair",
    "ChenPairs.Anchored.with_prime",
    "ChenPairs.Sieve.full_weight_iff",
    "ChenPairs.Sieve.one_mark_switch",
    "ChenPairs.Sieve.balanced_iff",
    "ChenPairs.Sieve.light_iff",
    "ChenPairs.Sieve.triples_eq",
    "ChenPairs.Sieve.corrected_identity",
    "ChenPairs.Sieve.balanced_eq_sum",
    "ChenPairs.Sieve.tupleCount_weighted",
    "ChenPairs.Sieve.starts_lower",
    "ChenPairs.Sieve.semiprimes_of_finite_pairs",
    "ChenPairs.Sieve.eventual_cover_of_finite_pairs",
    "ChenPairs.Sieve.progression_cofactor",
    "ChenPairs.Sieve.progression_le_shift",
    "ChenPairs.Sieve.sifted_upper",
    "ChenPairs.Sieve.progression_upper",
    "ChenPairs.Sieve.covered_upper",
    "ChenPairs.Sieve.outer_upper",
    "ChenPairs.Sieve.inner_lower",
    "ChenPairs.Sieve.separated_lower",
    "ChenPairs.Sieve.separated_count",
    "ChenPairs.Sieve.separated_infinite",
    "ChenPairs.Sieve.outer_negligible",
    "ChenPairs.Sieve.eventual_cover_iff",
]


def run(*args, **kwargs):
    print("+", *args, flush=True)
    return subprocess.run(args, check=True, **kwargs)


def pins():
    def packages(root):
        data = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
        return {p["name"]: p["rev"] for p in data["packages"]}

    expected = packages(FORMAL)
    expected["ChenTheorem"] = "11dcca8fc3ab340358503278c46d72aef072a6e7"
    if packages(ROOT) != expected:
        raise SystemExit("Package revisions differ from the pinned upstream manifest")
    for name, rev in expected.items():
        path = PACKAGES / name
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True)
        if actual.strip() != rev:
            raise SystemExit(f"Unexpected revision for {name}")
        run("git", "-C", path, "diff", "--exit-code", "HEAD", "--")
    run(sys.executable, "-B", "scripts/check_dependencies.py", cwd=FORMAL)


def replay(exporter, nanoda):
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / "shift.ndjson"
        config = Path(tmp) / "nanoda.json"
        with proof.open("wb") as stream:
            run("lake", "env", exporter, "ChenPairs", "--", *TARGETS, stdout=stream)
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
        for name in TARGETS:
            if f"theorem {name}" not in result.stdout:
                raise SystemExit(f"Missing theorem in external checker output: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", nargs=2, metavar=("LEAN4EXPORT", "NANODA_BIN"),
                        type=Path, help="paths to the two executables")
    args = parser.parse_args()
    binaries = [p.resolve(strict=True) for p in args.replay] if args.replay else []
    os.chdir(ROOT)
    run("lake", "build", "ChenTheorem", "ChenPairs")
    pins()
    if binaries:
        replay(*binaries)
    for name in ("AuditAnalysis", "AuditSieve", "Audit", "AuditAll"):
        run("lake", "env", "lean", FORMAL / (name + ".lean"))


if __name__ == "__main__":
    main()
