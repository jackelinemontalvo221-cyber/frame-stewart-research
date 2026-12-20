"""Check the identity and axiom inventory of the two Lean proof exports.

This complements kernel replay. It does not try to type-check terms in Python.
Usage: python -B check_exports.py PATH_TO_CHECKOUT core.ndjson solution.ndjson
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

COMMITS = {
    "941154e5b43051f800da2db9b5345c36c0b02c5d",
    "b9e78a11649fbbb41541add27ec144b9d1f06642",
}
EXPECTED = {
    "Challenge.lean": "8c2304ef266c142b4657a5f798908a06754b53eafd5c7363e1d0b060d1314b5e",
    "Solution.lean": "41049b3d186ed6c1ab9d6ee87479a530ef35aa59d1ca05742ab4dd0f87409458",
}
AXIOMS = {("Classical", "choice"), ("propext",), ("Quot", "sound")}
CORE = {
    ("Hanoi", "frame_stewart_exact"),
    ("Hanoi", "frameStewart_recurrence"),
    ("Hanoi", "grosu_exact"),
    ("Hanoi", "Replay", "AllPegWitness", "upgrade"),
}
END = {("Arxiv", "2505.12941", "frame_stewart"), ("FrameStewart", "optimal")}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def source(root):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *args]).strip()

    commit = git("rev-parse", "HEAD").decode()
    require(commit in COMMITS, "unrecognized source revision")
    require(not git("status", "--porcelain", "--untracked-files=no"), "modified source tree")
    files = list((root / "Hanoi").glob("*.lean"))
    require(len(files) == 53, "unexpected module count")
    for filename, expected in EXPECTED.items():
        raw = (root / filename).read_bytes()
        require(sha256(raw).hexdigest() == expected, f"source hash mismatch for {filename}, check LF")
    a = (root / "Challenge.lean").read_text(encoding="utf8").splitlines()
    b = (root / "Solution.lean").read_text(encoding="utf8").splitlines()
    require(a[77:79] == b[252:254], "comparator theorem header differs")
    print(f"source {commit}, {len(files)} modules, both Palomar file hashes match")


def inspect(path, expected):
    # A quoted namespace component can itself contain a period. Keep it atomic.
    names = {0: ()}
    axioms, theorems = set(), set()
    counts = Counter()
    with path.open(encoding="utf8") as stream:
        version = json.loads(next(stream))["meta"]
        require(version["lean"]["githash"] == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
                "unexpected compiler revision")
        require(version["format"]["version"] == "3.1.0", "unexpected export version")
        for line in stream:
            obj = json.loads(line)
            if "in" in obj:
                k = obj.get("str", obj.get("num"))
                names[obj["in"]] = names[k["pre"]] + (k.get("str", k.get("i")),)
            for key in ("axiom", "thm"):
                if key in obj:
                    counts[key] += 1
                    n = names[obj[key]["name"]]
                    (axioms if key == "axiom" else theorems).add(n)
    require(axioms == AXIOMS and counts["axiom"] == 3, f"unexpected axioms {axioms}")
    require(expected <= theorems, f"missing theorems {expected - theorems}")
    print(path.name, dict(counts), "axioms:", ", ".join(".".join(n) for n in sorted(axioms)))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    source(Path(sys.argv[1]))
    inspect(Path(sys.argv[2]), CORE)
    inspect(Path(sys.argv[3]), CORE | END)
