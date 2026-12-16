"""Exact check of three-cover weights through 64 evacuated disks.

Use Python 3.9+ without -O. All calculations use integers.
"""
from pathlib import Path
from check_short_62 import caps, cost, fee


DEN = 10_000_000


def patterns():
    yield "1111", 52, 167
    for i in range(4):
        p = ["1"]*4
        p[i] = "5"
        yield "".join(p), 51, 151
        if i:
            p[i] = "7"
            yield "".join(p), 50, 135
    yield "7311", 50, 135
    yield "7112", 50, 136
    yield "7111", 50, 137
    for i in range(4):
        p = ["5"]*4
        p[i] = "1"
        yield "".join(p), 48, 107
        yield "".join(p), 49, 119
        for j in range(1, 4):
            if j == i:
                continue
            p = ["1"]*4
            p[i], p[j] = "5", "7"
            yield "".join(p), 48, 112
            yield "".join(p), 49, 119


def expand(digits):
    # 0 = H to step 3; -2 = within a block, over two new moves.
    # A positive entry is the remaining length including the left endpoint.
    segments = []
    for i, a in enumerate(map(int, digits)):
        while a >= 5:
            segments.append(0 if not segments else -2)
            a -= 2
        segments.append(a)
    return segments


def limits(segments, k):
    right = caps(segments, k)
    for i, a in enumerate(segments, 1):
        if a > 0:
            continue
        for key in list(right):
            if key.startswith((f"{i}:L:w:", f"{i}:R:w:", f"{i}:w:w:", f"{i}:early:")):
                del right[key]
        if a == 0:
            right[f"{i}:startf"] = 1
        else:
            right[f"{i}:cross"] = 1
    return right


def mass(w, i, u, z, q, m):
    value = fee(w, i, u, z, q, m)
    if m == 1:
        if u == "h" and z == "f":
            value += w.get(f"{i}:startf", 0)
        if (u, z) in (("f", "x"), ("x", "f")):
            value += w.get(f"{i}:cross", 0)
    return value


def audit(segments, j, w):
    assert 1 <= j < len(segments)
    assert set(w) <= set(limits(segments, 0)) and min(w.values()) > 0
    assert w.get("n", 0) <= 16*DEN
    # A disk at rest on x across the minimum must stay there from the
    # first observation to the end. Otherwise it may still rest on w.
    for fixed in (False, True):
        layer = {("h", 0): w.get("n", 0)}
        for i, a in enumerate(segments, 1):
            next_layer = {}
            targets = "xo" if i == len(segments) else "xwf"
            for (u, p), value in layer.items():
                for z in ("x" if fixed else targets):
                    for q in range(p, 16):
                        m = q-p
                        if fixed and i > 1 and m:
                            continue
                        if m == 0:
                            idle_x = u == z == "x" and (fixed or i-1 != j)
                            idle_w = (a == 0 and z == "w") or (a == -2 and u == z == "w")
                            if not (idle_x or idle_w):
                                continue
                        if m == 1:
                            if u == z == "x" or (a == -2 and u == z):
                                continue
                            if a >= 3 and u == "f" and z != "x":
                                continue
                        paid = value + mass(w, i, u, z, q, m)
                        key = z, q
                        if key not in next_layer or paid < next_layer[key]:
                            next_layer[key] = paid
            layer = next_layer
        assert layer
        for (u, q), value in layer.items():
            assert value >= DEN*(16-q), (segments, j, fixed, u, q, value)


def read():
    rows = {}
    path = Path(__file__).with_name("three64_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        if not line or line.startswith("#"):
            continue
        code, j, *terms = line.split()
        w = {}
        for entry in terms:
            label, number = entry.split("=")
            assert label not in w
            w[label] = int(number)
        key = code, int(j)
        assert key not in rows
        rows[key] = w
    return rows


def check():
    rows = read()
    seen = set()
    margins = {}
    for code, k, budget in patterns():
        segments = expand(code)
        right = limits(segments, k)
        for j in range(1, len(segments)):
            w = rows[code, j]
            if (code, j) not in seen:
                audit(segments, j, w)
                seen.add((code, j))
            gap = DEN*(370+budget)-cost(right, w)
            assert gap > 0, (code, k, j, gap)
            margins[k] = min(margins.get(k, gap), gap)
    assert seen == set(rows)
    print(f"Checked {len(seen)} three-cover rows; margins in 1/{DEN}: {margins}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
