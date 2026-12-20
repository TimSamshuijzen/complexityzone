"""Audit the pinned Chen source and optionally replay the pair, cutoff and mean-square proofs in Nanoda."""

import argparse
import json
import os
import re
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

CUTOFF_TARGETS = [
    "TupleTransfer.Explicit.theta_uniform",
    "TupleTransfer.Explicit.log_grows",
    "TupleTransfer.Explicit.double_grows",
    "TupleTransfer.Explicit.cutoff_grows",
    "TupleTransfer.Explicit.cutoff_mono",
    "TupleTransfer.Explicit.budget_grows",
    "TupleTransfer.Explicit.Room.tp",
    "TupleTransfer.Explicit.Room.to_one",
    "TupleTransfer.Explicit.Room.lp",
    "TupleTransfer.Explicit.Room.xp",
    "TupleTransfer.Explicit.Room.q_le",
    "TupleTransfer.Explicit.Room.b_le",
    "TupleTransfer.Explicit.Room.t_le_log",
    "TupleTransfer.Explicit.Room.xlarge",
    "TupleTransfer.Explicit.rooms",
    "TupleTransfer.Explicit.rate_bounds",
    "TupleTransfer.Explicit.Room.four",
    "TupleTransfer.Explicit.Room.long",
    "TupleTransfer.Explicit.Room.lx",
    "TupleTransfer.Explicit.Room.gap",
    "TupleTransfer.Explicit.unweight",
    "TupleTransfer.Explicit.mark_nonneg",
    "TupleTransfer.Explicit.ready",
    "TupleTransfer.Explicit.Room.power",
    "TupleTransfer.Explicit.Room.cost",
    "TupleTransfer.Explicit.prefix_bound",
    "TupleTransfer.Explicit.block_mono",
    "TupleTransfer.Explicit.block_size",
    "TupleTransfer.Explicit.Room.lt_x",
    "TupleTransfer.Explicit.Room.unit",
    "TupleTransfer.Explicit.block_estimate",
    "TupleTransfer.Explicit.slice_estimate",
    "TupleTransfer.Explicit.slice_size",
    "TupleTransfer.Explicit.regular_slice",
    "TupleTransfer.Explicit.regular_cell",
    "TupleTransfer.Explicit.window_slice",
    "TupleTransfer.Explicit.regular_window",
    "TupleTransfer.Explicit.local_bounds",
    "TupleTransfer.Explicit.Regular.lower",
    "TupleTransfer.Explicit.Regular.factor",
    "TupleTransfer.Explicit.ideal_bound",
    "TupleTransfer.Explicit.product_error",
    "TupleTransfer.Explicit.offset",
    "TupleTransfer.Explicit.cell_error",
    "TupleTransfer.Explicit.class_error",
    "TupleTransfer.Explicit.baseline_error",
    "TupleTransfer.Explicit.box_error",
    "TupleTransfer.Explicit.choice_margin",
    "TupleTransfer.Explicit.calibrate",
    "TupleTransfer.Explicit.calibrated_through",
    "TupleTransfer.Explicit.slow",
    "TupleTransfer.Explicit.averaged",
    "TupleTransfer.Explicit.independent_limit",
]

MEAN_TARGETS = [
    "Cslib.NumberTheory.VaughanIdentity.norm_sum_vonMangoldt_fourierChar_le",
    "TupleTransfer.MeanSquare.model_test",
    "TupleTransfer.MeanSquare.expected_shift",
    "TupleTransfer.MeanSquare.theta_bound",
    "TupleTransfer.MeanSquare.accurate",
    "TupleTransfer.MeanSquare.approx_test",
    "TupleTransfer.MeanSquare.major_bound",
    "TupleTransfer.MeanSquare.minor_bound",
    "TupleTransfer.MeanSquare.uniform_fourier",
    "TupleTransfer.MeanSquare.parseval",
    "TupleTransfer.MeanSquare.bessel",
    "TupleTransfer.MeanSquare.main_bound",
    "TupleTransfer.MeanSquare.series_tail",
    "TupleTransfer.MeanSquare.twin_le",
    "TupleTransfer.MeanSquare.weighted_mean_square",
    "TupleTransfer.MeanSquare.count_sum",
    "TupleTransfer.MeanSquare.remove_weights",
    "TupleTransfer.MeanSquare.count_bound",
    "TupleTransfer.MeanSquare.hardy_littlewood_mean_square",
    "TupleTransfer.MeanSquare.relative_mean_square",
    "TupleTransfer.MeanSquare.almost_all_even",
    "TupleTransfer.MeanSquare.full_mean_square",
    "TupleTransfer.MeanSquare.relative_rate",
    "TupleTransfer.MeanSquare.exception_rate",
    "TupleTransfer.MeanSquare.theta_power",
    "TupleTransfer.MeanSquare.accurate_power",
    "TupleTransfer.MeanSquare.uniform_fourier_power",
    "TupleTransfer.MeanSquare.band_identity",
    "TupleTransfer.MeanSquare.centered_identity",
    "TupleTransfer.MeanSquare.short_bessel",
    "TupleTransfer.MeanSquare.cancellation_bound",
    "TupleTransfer.MeanSquare.weighted_envelope",
    "TupleTransfer.MeanSquare.reverse_invert",
    "TupleTransfer.MeanSquare.localized_power",
    "TupleTransfer.MeanSquare.transition_power",
    "TupleTransfer.MeanSquare.weighted_of_band",
    "TupleTransfer.MeanSquare.weighted_power",
    "TupleTransfer.MeanSquare.fixed_band_power",
    "TupleTransfer.MeanSquare.count_of_band",
    "TupleTransfer.MeanSquare.count_power",
    "TupleTransfer.MeanSquare.mean_square_power",
    "TupleTransfer.MeanSquare.relative_mean_square_power",
    "TupleTransfer.MeanSquare.relative_rate_power",
    "TupleTransfer.MeanSquare.tolerance_limit",
    "TupleTransfer.MeanSquare.exceptions_power",
    "TupleTransfer.MeanSquare.subset_exceptions",
    "TupleTransfer.MeanSquare.window_exceptions",
    "TupleTransfer.MeanSquare.subset_rate",
    "TupleTransfer.MeanSquare.subset_mean_square",
    "TupleTransfer.MeanSquare.PairTest.detector_second",
    "TupleTransfer.MeanSquare.PairTest.normalizer_lower",
    "TupleTransfer.MeanSquare.PairTest.pair_ceiling",
    "TupleTransfer.MeanSquare.PairTest.ceiling_rms",
    "TupleTransfer.MeanSquare.edge_power",
    "TupleTransfer.MeanSquare.power_parts",
    "TupleTransfer.MeanSquare.skew_norm",
    "TupleTransfer.MeanSquare.residual_ends",
    "TupleTransfer.MeanSquare.prime_edge_power",
    "TupleTransfer.MeanSquare.imaginary_edge_power",
    "TupleTransfer.MeanSquare.prime_band_power",
    "TupleTransfer.MeanSquare.logarithmic_band_power",
    "TupleTransfer.MeanSquare.prime_variation",
    "TupleTransfer.MeanSquare.band_of_real",
    "TupleTransfer.MeanSquare.count_of_real_band",
    "TupleTransfer.MeanSquare.real_band_logarithmic",
    "TupleTransfer.MeanSquare.band_local_energy",
    "TupleTransfer.MeanSquare.power_of_quiet",
    "TupleTransfer.MeanSquare.term_energy",
    "TupleTransfer.MeanSquare.resonance_unique",
    "TupleTransfer.MeanSquare.isolate",
    "TupleTransfer.MeanSquare.residual_local_energy",
    "TupleTransfer.MeanSquare.level_spec",
    "TupleTransfer.MeanSquare.level_grows",
    "TupleTransfer.MeanSquare.quiet_of_checks",
    "TupleTransfer.MeanSquare.real_of_checks",
    "TupleTransfer.MeanSquare.quietWidth_lower",
    "TupleTransfer.MeanSquare.starts_ordered",
    "TupleTransfer.MeanSquare.model_series_power",
    "TupleTransfer.MeanSquare.signedPower_eq",
    "TupleTransfer.MeanSquare.signed_comparison",
    "TupleTransfer.MeanSquare.signed_power_adaptive",
    "TupleTransfer.MeanSquare.real_of_signed",
    "TupleTransfer.MeanSquare.real_band_adaptive",
    "TupleTransfer.MeanSquare.progressionStart_limit",
    "TupleTransfer.MeanSquare.shortStart_limit",
    "TupleTransfer.MeanSquare.adaptive_nonempty",
    "TupleTransfer.MeanSquare.count_adaptive",
    "TupleTransfer.MeanSquare.mean_square_adaptive",
    "TupleTransfer.MeanSquare.relative_mean_square_adaptive",
    "TupleTransfer.MeanSquare.relative_rate_adaptive",
    "TupleTransfer.MeanSquare.Spacing.unique",
    "TupleTransfer.MeanSquare.Spacing.separated",
    "TupleTransfer.MeanSquare.Spacing.harmonic_offset",
    "TupleTransfer.MeanSquare.Spacing.off_arc",
    "TupleTransfer.MeanSquare.Sliding.gallagher",
    "TupleTransfer.MeanSquare.Sliding.block_error",
    "TupleTransfer.MeanSquare.Sliding.block_mean",
    "TupleTransfer.MeanSquare.on_arc",
    "TupleTransfer.MeanSquare.local_of_resonance",
    "TupleTransfer.MeanSquare.quiet_of_mean",
    "TupleTransfer.MeanSquare.Sliding.quiet_of_room",
    "TupleTransfer.MeanSquare.Sliding.mean_of_uniform",
    "TupleTransfer.MeanSquare.Checks.shortMean",
    "TupleTransfer.MeanSquare.wide_of_checks",
    "TupleTransfer.MeanSquare.quietWidth_wide",
    "TupleTransfer.MeanSquare.wide_ordered",
    "TupleTransfer.MeanSquare.real_band_wide",
    "TupleTransfer.MeanSquare.Sliding.threshold_le",
    "TupleTransfer.MeanSquare.power_off_arc",
    "TupleTransfer.MeanSquare.power_obstruction",
    "TupleTransfer.MeanSquare.start_of_power_mean",
    "TupleTransfer.MeanSquare.real_band_two_thirds",
    "TupleTransfer.MeanSquare.real_band_three_quarters",
    "TupleTransfer.MeanSquare.mean_square_of_power_mean",
    "TupleTransfer.MeanSquare.Sliding.ShortMean.of_interior",
    "TupleTransfer.MeanSquare.power_mean_of_selberg",
    "TupleTransfer.MeanSquare.real_band_of_selberg",
    "TupleTransfer.MeanSquare.RootBound.theta_diff",
    "TupleTransfer.MeanSquare.RootBound.theta",
    "TupleTransfer.MeanSquare.Sliding.endpoint_identity",
    "TupleTransfer.MeanSquare.Sliding.interval_variance",
    "TupleTransfer.MeanSquare.Sliding.interior_of_center",
    "TupleTransfer.MeanSquare.selberg_of_root",
    "TupleTransfer.MeanSquare.Sliding.variance_mass",
    "TupleTransfer.MeanSquare.Sliding.interior_of_rms",
    "TupleTransfer.MeanSquare.Sliding.start_of_rms",
    "TupleTransfer.MeanSquare.real_band_rms",
    "TupleTransfer.MeanSquare.rms_of_checks",
    "TupleTransfer.MeanSquare.rms_ordered",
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


def replay(exporter, nanoda, module, targets):
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / "shift.ndjson"
        config = Path(tmp) / "nanoda.json"
        with proof.open("wb") as stream:
            run("lake", "env", exporter, module, "--", *targets, stdout=stream)
        config.write_text(json.dumps({
            "export_file_path": str(proof),
            "num_threads": 3,
            "stack_size_bytes": 67108864,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": targets,
            "pp_to_stdout": True,
            "pp_options": {"proofs": False},
            "print_success_message": True,
        }), encoding="utf-8")
        result = run(nanoda, config, stdout=subprocess.PIPE, encoding="utf-8")
        print(result.stdout)
        found = set(re.findall(r"^theorem (\S+)\s", result.stdout, re.MULTILINE))
        for name in targets:
            if name not in found:
                raise SystemExit(f"Missing theorem in external checker output: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", nargs=2, metavar=("LEAN4EXPORT", "NANODA_BIN"),
                        type=Path, help="paths to the two executables")
    args = parser.parse_args()
    binaries = [p.resolve(strict=True) for p in args.replay] if args.replay else []
    os.chdir(ROOT)
    run("lake", "build", "ChenTheorem", "ChenPairs", "ExplicitCutoff", "MeanSquare")
    pins()
    if binaries:
        replay(*binaries, "ChenPairs", TARGETS)
        replay(*binaries, "ExplicitCutoff", CUTOFF_TARGETS)
        replay(*binaries, "MeanSquare", MEAN_TARGETS)
    for name in ("AuditAnalysis", "AuditSieve", "Audit", "AuditAll"):
        run("lake", "env", "lean", FORMAL / (name + ".lean"))


if __name__ == "__main__":
    main()
