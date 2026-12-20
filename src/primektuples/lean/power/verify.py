"""Build the power range and optionally replay its proofs outside Lean."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

from prepare import HERE, prepare


GRH = HERE / ".lake/packages/GRH"
REV = "88a692271d095487f7baff924376d13a45ad551d"
DIGEST = "364da7f0cd00fda14af37ce4aaccce98959ccc08e26347755f1af4000d757397"
OUTPUT = HERE / ".lake/build/lib/lean/PowerRange.olean"


def run(*cmd, **kwargs):
    return subprocess.run(cmd, check=True, **kwargs)


def unpack(archive):
    """Use only the pinned release. Requires Python 3.14 with zstd."""
    checkout = subprocess.check_output(["git", "-C", GRH, "rev-parse", "HEAD"], text=True)
    if checkout.strip() != REV:
        raise SystemExit("Unexpected GRH revision")
    with archive.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != DIGEST:
            raise SystemExit("Unexpected archive digest")
    seen = set()
    with tarfile.open(archive, mode="r|zst") as tar:
        for entry in tar:
            name = entry.name.removeprefix("./")
            if not (entry.isfile() and re.fullmatch(
                r"(?:(?:Lib|New)/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+|Main|Statements|GRHPort)\.olean",
                name) and (GRH / "src" / name).with_suffix(".lean").is_file() and name not in seen):
                raise SystemExit(f"Unexpected entry {name}")
            seen.add(name)
            tar.extract(entry, GRH / ".lake/build/lib/lean", filter="data")
    if len(seen) != 803:
        raise SystemExit("Incomplete GRH release")


def replay(exporter, nanoda, module, target, show):
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / "proof.ndjson"
        config = Path(tmp) / "nanoda.json"
        with proof.open("wb") as stream:
            run("lake", "env", exporter, module, "--", target, stdout=stream)
        config.write_text(json.dumps({
            "export_file_path": str(proof),
            "num_threads": 2,
            "stack_size_bytes": 67108864,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": [target, *show],
            "pp_to_stdout": True,
            "pp_options": {"proofs": False},
            "print_success_message": True,
        }), encoding="utf-8")
        result = run(nanoda, config, stdout=subprocess.PIPE, encoding="utf-8")
        print(result.stdout)
        if not re.search(r"^theorem " + re.escape(target) + r"\s", result.stdout, re.M):
            raise SystemExit(f"Missing theorem in external checker output {target}")


def replay_blocks(exporter, nanoda):
    replay(exporter, nanoda, "PowerRange.RootTransfer", "TupleTransfer.MeanSquare.root_conclusions",
           ["TupleTransfer.MeanSquare.sharp_conclusions", "TupleTransfer.MeanSquare.RootBound",
            "TupleTransfer.MeanSquare.SharpConclusions", "TupleTransfer.MeanSquare.sharpThreshold",
            "TupleTransfer.MeanSquare.log21_conclusions", "TupleTransfer.MeanSquare.RootBands.Complement.moment",
            "TupleTransfer.MeanSquare.RootBands.crowd", "TupleTransfer.MeanSquare.block_conclusions",
            "TupleTransfer.MeanSquare.blockThreshold", "TupleTransfer.MeanSquare.iteratedThreshold",
            "TupleTransfer.MeanSquare.log19_conclusions", "TupleTransfer.MeanSquare.RootBands.rectangle",
            "TupleTransfer.MeanSquare.RootBands.progression", "TupleTransfer.MeanSquare.RootBands.BlockData.sharp",
            "TupleTransfer.MeanSquare.RootBands.inner_bound", "TupleTransfer.MeanSquare.RootBands.mangoldt",
            "TupleTransfer.MeanSquare.RootBands.signed_blocks", "TupleTransfer.MeanSquare.RootBands.Switch.transfer"])
    replay(exporter, nanoda, "PowerRange.BandSwitch", "TupleTransfer.MeanSquare.RootBands.Switch.strict_cancel",
           ["TupleTransfer.MeanSquare.RootBands.Switch.cancel"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="pinned grh-port-oleans.tar.zst")
    parser.add_argument("--replay", nargs=2, metavar=("LEAN4EXPORT", "NANODA_BIN"), type=Path)
    args = parser.parse_args()
    archive = args.archive.resolve(strict=True) if args.archive else None
    binaries = [p.resolve(strict=True) for p in args.replay] if args.replay else []
    os.chdir(HERE)
    prepare()
    if archive:
        run("lake", "build", "PowerRange.Transfer", "PowerRange.RootTransfer")
        unpack(archive)
        run("lake", "env", "lean", "-o", OUTPUT, "PowerRange.lean")
    else:
        run("lake", "build", "PowerRange")
    if binaries:
        replay(*binaries, "PowerRange.Transfer", "TupleTransfer.MeanSquare.conclusions_of_online",
               ["TupleTransfer.MeanSquare.OnLine"])
        replay_blocks(*binaries)
        replay(*binaries, "GRHPort", "LFunction_eq_zero_re", ["DirichletLZerosOnLine"])


if __name__ == "__main__":
    main()
