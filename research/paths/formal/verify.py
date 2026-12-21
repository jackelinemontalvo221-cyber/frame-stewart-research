"""Recompile and replay the local lemmas against the pinned Hanoi modules.

Pass --bin if the Lean 4.36.0 programs are not on PATH. Only checked-out
sources from this project and the prebuilt upstream modules are required.
"""
from argparse import ArgumentParser
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PIN = "b9e78a11649fbbb41541add27ec144b9d1f06642"
TARGETS = {
    "Visitor": ["record_move_is_last", "no_heavier_visitors"],
    "Shortcut": ["parked", "strictDescent", "peakReturns"],
    "Parity": ["single_switch", "forced_every", "strict_cost", "odd_blocks"],
    "Coverage": ["map_pattern", "add_star", "pair", "splice", "number", "project_pattern"],
    "Insert": ["oneMore", "noFreeCut", "thirdSettles", "physicalThirdSettles"],
    "Third": ["cap", "outerCost", "settles", "ofObserved"],
    "Budget": ["half_cost", "price_drop", "settled"],
    "Arranged": ["observedWindow", "ofObserved", "ordered"],
    "Columns": ["front", "layout", "prepend", "three"],
    "Metric": ["project", "splitFull", "returnHalf"],
    "FirstSplit": ["ofShortest", "Half.firstCut", "Cut.cells", "Cut.upperHalf"],
    "Bridge": ["weave", "splice_exists", "cheapest", "asStage", "price_up"],
    "Lift": ["active", "pattern", "fullEnd"],
    "Gather": ["settled", "original", "originalAt"],
    "Halves": ["firstHalf", "prices", "afterHome"],
    "Splice": ["joined"],
    "Terms": ["parent"],
    "Father": ["grow", "early", "layout"],
    "Base": ["tightAt", "tight", "ordered", "pattern", "initial"],
    "Joining": ["make", "Joint.stage"],
    "Induction": ["settle", "extend", "rows", "levels"],
    "Endpoints": ["occupied", "ranks", "slice", "exactColumns"],
    "Main": ["midpoint", "minimum_iff", "ofLeastLength"],
    "Five": ["sizes", "levelSeven", "five_98_120", "five_98", "five_120"],
    "Converse": ["Admissible.ofExact", "Admissible.cell", "assemble", "half", "extend", "realized"],
    "CountFive": ["codes", "triples98", "triples120"],
    "Unique": ["uniqueColumns", "sameCodes"],
    "Positions": ["count", "countFive", "count98to120", "count98", "count120"],
    "CountAll": ["codes_unique", "codes_mem", "codes_length", "countCodes", "countBoards"],
    "Schedule": ["fromSplit", "Timed.lift", "front", "freeze", "earlyRanks"],
    "Timing": ["three", "next", "rows", "half"],
    "Shuffle": ["combine", "decompose", "interleave", "Side.metric", "pair", "characterize"],
    "Projection": ["Minimum.transfer", "ofTiming", "interleave", "projected", "characterize"],
    "Locks": ["fromSchedules", "allPairs", "five", "five98", "five120"],
    "ShortCore": ["bottom_spec", "price"],
    "ShortLower": ["necessary"],
    "ShortBuild": ["backward"],
    "Short": ["criterion", "sufficient", "byColumns", "triangular", "sparse"],
    "Classification": ["realize", "atLevel", "classify"],
    "Profile": ["count", "endpoints", "breakpoint", "reflected", "weak", "riseAt", "maximum"],
    "Plateau": ["ratio", "dominant", "saturation", "peak", "peakBoards"],
    "Early": ["compressed", "forward", "necessary"],
    "Advance": ["block_bound", "initial", "limit", "upper", "five"],
}


def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--repo", type=Path,
                        default=ROOT / "local-verify" / "frame-stewart-lean")
    parser.add_argument("--lean4lean", type=Path,
                        help="Optionally recheck each local module with Lean4Lean")
    args = parser.parse_args()
    repo = args.repo.resolve()
    if args.bin:
        os.environ["PATH"] = str(args.bin.resolve()) + os.pathsep + os.environ["PATH"]
    rev = run("git", "-C", repo, "rev-parse", "HEAD", capture_output=True).stdout
    if rev.decode().strip() != PIN:
        raise RuntimeError(f"Expected the upstream commit {PIN}")
    run("git", "-C", repo, "diff", "--quiet", "HEAD", "--", "Hanoi")
    version = run("lean", "--version", capture_output=True).stdout.decode()
    if "version 4.36.0" not in version:
        raise RuntimeError(version)
    print(version.strip(), flush=True)
    built = repo / ".lake" / "build" / "lib" / "lean"
    if not (built / "HanoiReplay.olean").is_file():
        raise RuntimeError("Build HanoiAllExact first")
    work = ROOT / "local-verify"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="check-paths-", dir=work) as tmp:
        out = Path(tmp)
        os.environ["LEAN_PATH"] = os.pathsep.join([str(out), str(built)])
        names = []
        for module, targets in TARGETS.items():
            run("lean", "-t0", "-DwarningAsError=true", "-R", HERE,
                "-o", out / (module + ".olean"), HERE / (module + ".lean"))
            namespace = {"Gather": "GatherStage", "Induction": "Global",
                         "Five": "FivePegs", "Unique": "Converse", "ShortCore": "Short",
                         "ShortLower": "Short", "ShortBuild": "Short"}.get(module, module)
            names.extend("Hanoi.Replay." + namespace + "." + a for a in targets)
            if args.lean4lean:
                run(args.lean4lean.resolve(), module)
            print("compiled", module, flush=True)
        audit = out / "AuditStructure.lean"
        code = "".join("import " + m + "\n" for m in TARGETS)
        code += "".join("#print axioms " + t + "\n" for t in names)
        audit.write_text(code, encoding="utf-8")
        checks = run("lean", "-t0", "-R", out, "-o", out / "AuditStructure.olean",
                     audit, capture_output=True)
        report = checks.stdout.decode("utf-8")
        for name in names:
            if f"'{name}' does not depend on any axioms" in report.splitlines():
                continue
            match = re.search(re.escape("'" + name + "' depends on axioms: [")
                              + r"([^\]]*)\]", report)
            if match is None or not set(match[1].split(", ")) <= {
                    "propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(f"Inspect the axioms of {name}\n{report}")
        print(report.strip(), flush=True)
        export = out / "paths.ndjson"
        with export.open("wb") as output:
            run("leanexport", "AuditStructure", "--", *names, stdout=output)
        run("leanchecker-paranoid", "--from-export", export)
        print("kernel replay passed for", len(names), "declarations", flush=True)


if __name__ == "__main__":
    main()
