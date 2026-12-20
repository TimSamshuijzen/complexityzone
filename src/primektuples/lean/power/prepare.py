"""Assemble the Lean 4.33 version of the shared mean-square argument."""

from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "chen" / "MeanSquare"


def use_prefix(source):
    begin = source.index("import ChenTheorem")
    end = source.index("open Chen.BombieriVinogradov")
    source = source[:begin] + "import AP.Prefix\n\n" + source[end:]
    begin = source.index("private lemma level ")
    end = source.index("lemma theta_power ")
    return (source[:begin] + source[end:]).replace(
        "(large_prefix u v)", "(root_prefix hroot.out u v)")


def prepare():
    modules = {}
    uses_prefix = set()

    def visit(name):
        if name in modules:
            return
        path = Path(name.replace(".", "/") + ".lean")
        source = (SHARED.parent / path).read_text(encoding="utf-8")
        deps = re.findall(r"^import (MeanSquare\.[\w.]+)$", source, re.M)
        for dep in deps:
            visit(dep)
        if name == "MeanSquare.Distribution":
            source = use_prefix(source)
        # Spacing and the initial Fourier lemmas are purely finite. Keep
        # their statements usable without a progression estimate.
        if name != "MeanSquare.Spacing" and (
                name == "MeanSquare.Distribution" or uses_prefix.intersection(deps)):
            uses_prefix.add(name)
            marker = ("def err (N n : ℕ) := residual (log N) n\n"
                      if name == "MeanSquare.Fourier" else "namespace TupleTransfer.MeanSquare\n")
            assert source.count(marker) == 1, name
            source = source.replace(marker, marker +
                "\nset_option linter.unusedSectionVars false\n"
                "variable [hroot : Fact RootBound]\n")
        if name == "MeanSquare.Vaughan.ExponentialSums":
            source = source.replace("trans_eq (by simp; norm_num)",
                                    "trans_eq (by norm_num [Circle.norm_coe])")
        target = HERE / path
        target.parent.mkdir(exist_ok=True, parents=True)
        if not target.exists() or source != target.read_text(encoding="utf-8"):
            target.write_text(source, encoding="utf-8")
        modules[name] = path

    visit("MeanSquare.RootBound")
    visit("MeanSquare.EndpointCancellation")
    return modules


if __name__ == "__main__":
    for module in prepare():
        print(module.replace(".", "/"))
