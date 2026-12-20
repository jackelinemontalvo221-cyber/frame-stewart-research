"""Positive and negative controls for leanchecker-paranoid on a closed export.

Uses a temporary duplicate, never modifies the original theorem or export.
The deliberately wrong proof term is the type Nat instead of the actual proof.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

from check_exports import require


def replay(path):
    result = subprocess.run(["leanchecker-paranoid", "--from-export", str(path)],
                            text=True, encoding="utf8", errors="replace",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return result.returncode, result.stdout


def bad_copy(src, dest):
    names = {0: ()}
    nat = None
    replaced = 0
    with src.open(encoding="utf8") as inp, dest.open("w", encoding="utf8", newline="\n") as out:
        for line in inp:
            obj = json.loads(line)
            if "in" in obj:
                part = obj.get("str", obj.get("num"))
                names[obj["in"]] = names[part["pre"]] + (part.get("str", part.get("i")),)
            if "const" in obj and names[obj["const"]["name"]] == ("Nat",):
                nat = obj["ie"]
            if "thm" in obj and names[obj["thm"]["name"]] == ("FrameStewart", "optimal"):
                require(nat is not None, "Nat missing")
                obj["thm"]["value"] = nat
                line = json.dumps(obj, separators=(",", ":")) + "\n"
                replaced += 1
            out.write(line)
    require(replaced == 1, "expected one copy of the theorem")


def main(src):
    code, output = replay(src)
    require(code == 0 and "accepts the solution" in output, output)
    print("Unchanged proof accepted")
    with TemporaryDirectory(prefix="hanoi-control-", dir=src.parent) as folder:
        altered = Path(folder) / "negative.ndjson"
        bad_copy(src, altered)
        code, output = replay(altered)
        print(output[:600])
        require(code != 0 and "rejects the solution" in output and
                "FrameStewart.optimal" in output and "type mismatch" in output.lower(),
                "expected the kernel to reject this precise type mismatch")
    print("Negative control passed")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
