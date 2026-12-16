"""Exact verification for unlimited disk count at b >= 8, slope 32.

Uses the common minimum-height tree and per-disk dynamic programs.
"""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from check_many_flow import DEN, X_CAP, check_tree
from check_mid64_flow import verify_path


def read():
    rows = {s: {} for s in range(8, 19)}
    filename = Path(__file__).with_name("high_weights.txt")
    for line in filename.read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        header, code, *terms = line.split()
        s = int(header)
        path = tuple(tuple(map(int, triple.split(":"))) for triple in code.split(","))
        w = {}
        for term in terms:
            key, text = term.split("=")
            if key in w or int(text) <= 0:
                raise ValueError(("invalid term", s, path, term))
            w[key] = int(text)
        if path in rows[s]:
            raise ValueError(("duplicate node", s, path))
        rows[s][path] = w
    return rows


def upper(s, w):
    caps = {"n": 55}
    for i in range(1, s+2):
        for key, limit in X_CAP.items():
            caps[f"x{i}.{key}"] = limit
        caps[f"c{i}"] = 3 if i == s+1 and s < 18 else 4
        caps[f"a{i}.2"], caps[f"a{i}.3"] = 6, 18
        if i >= 2:
            caps[f"u{i}"], caps[f"w{i}"] = 2, 2
            caps[f"r{i}.2"], caps[f"r{i}.3"] = 6, 18
            caps[f"d{i}.4"], caps[f"d{i}.2"] = 16, 5
            if i <= s:
                caps[f"f{i}"], caps[f"o{i}"] = 8, 6
    total = sum(caps[key]*value for key, value in w.items())
    if s <= 15:
        for i in range(1, s+2):
            shared = w.get(f"c{i}", 0) + w.get(f"o{i}", 0)
            total -= 2*min(shared, DEN//(4 if s == 15 else 2))
    return Fraction(total, DEN)-369


def expanded(s, w):
    prices = defaultdict(int, w)
    for i in range(2, s+1):
        both = prices.pop(f"o{i}", 0)
        prices[f"u{i}"] += both
        prices[f"w{i}"] += 2*both
    return prices


def check():
    for s, rows in read().items():
        check_tree(s, rows)
        budget = 13 if s == 15 else max(86-5*s, 30-s)
        largest = -369
        for path, w in rows.items():
            val = upper(s, w)
            if val >= budget+1:
                raise ValueError(("bound", s, path, val))
            verify_path(s, path, expanded(s, w))
            largest = max(largest, val)
        print(f"s={s} rows={len(rows):3} depth={max(map(len, rows))}"
              f" max={largest} < {budget+1}")


if __name__ == "__main__":
    check()
