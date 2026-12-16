"""Exact four-cover certificate through 64 disks, Python standard library."""

from collections import defaultdict
from itertools import product
from pathlib import Path

from check_many_flow import DEN, X_CAP
from check_mid64_flow import verify_path
from check_short_62 import savings


def capacities(pat, k):
    cap = {"n": k, "h1": 9 if pat[0] >= 5 else 18, "a1.3": 18}
    for i, length in enumerate(pat, 1):
        for suffix, limit in X_CAP.items():
            cap[f"x{i}.{suffix}"] = limit
        if i < 5:
            cap[f"c{i}"] = 2 + max(0, 3-length)
        else:
            cap["c5"] = 3 if length == 1 else 2
        if i == 1:
            continue
        cap[f"u{i}"] = 2
        cap[f"o{i}"] = 4 + max(0, 3-length)
        cap[f"r{i}.3"] = 18
        cap[f"d{i}.2"] = 5
        cap[f"d{i}.4"] = 16
        if i < 5:
            cap[f"f{i}"] = 7 if length >= 4 else 8
            cap[f"j{i}"] = 11 if length >= 4 else 18
    return cap


def expand(weights):
    # Grouped costs expressed by direct-move and two-move columns.
    # In verify_path, f1 counts exterior-to-exterior two-move disks.
    w = defaultdict(int, weights)
    h = w.pop("h1", 0)
    w["c1"] += h
    w["f1"] += h
    for i in range(2, 6):
        joint = w.pop(f"j{i}", 0)
        orient = joint + w.pop(f"o{i}", 0)
        w[f"u{i}"] += orient
        w[f"w{i}"] += 2 * orient
        w[f"c{i}"] += joint
        w[f"f{i}"] += joint
    return w


def records():
    path = Path(__file__).with_name("four64_flow_weights.txt")
    allowed = set(capacities((1,)*5, 0))
    for line in path.read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        tag, *terms = line.split()
        if tag not in ("1", "2", "3", "4", "12", "13", "14"):
            raise ValueError(("unknown split", tag))
        splits = [(1, int(tag[0]), 5)]
        if len(tag) == 2:
            splits.append((2, int(tag[1]), 5))
        w = {}
        for term in terms:
            key, value = term.split("=")
            if key not in allowed or key in w or int(value) <= 0:
                raise ValueError(("invalid column", term))
            w[key] = int(value)
        if w.get("n", 0) > 16 * DEN:
            raise ValueError("disk coefficient exceeds 16")
        verify_path(4, splits, expand(w))
        yield tag, w


def patterns():
    # Lower bounds of bins; 5 in the upper bounds means no upper bound.
    for pat in product((1, 2, 3, 5), *(3*[(1, 2, 3, 4)]), (1, 2, 3)):
        upper = tuple(v if v <= 2 else 4 if i == 1 and v == 3 else
                      3 if i < 5 and v == 3 else 5
                      for i, v in enumerate(pat, 1))
        six = 90 + savings(upper, 6)
        three = 98 + savings(upper, 3)
        yield pat, 47, six
        yield pat, 48, max(six, three)
        yield pat, 49, three + 16


def check():
    rows = list(records())
    count, margins = 0, {}
    for pat, k, base in patterns():
        cap = capacities(pat, k)
        bounds = [(tag, sum(cap[key]*v for key, v in w.items())) for tag, w in rows]
        # If the first split is 1, use either its own bound or the
        # refinement at the second split. All three refinements are tested.
        for leaf in ("12", "13", "14", "2", "3", "4"):
            best = min(v for tag, v in bounds if leaf.startswith(tag))
            gap = (370 + base)*DEN - best
            if gap <= 0:
                raise ValueError(("insufficient bound", pat, k, leaf, gap))
            margins[k] = min(margins.get(k, gap), gap)
            count += 1
    print(f"Verified {len(rows)} weights and {count} comparisons.")
    print(f"Minimum strict margins, denominator {DEN}: {margins}")


if __name__ == "__main__":
    check()
