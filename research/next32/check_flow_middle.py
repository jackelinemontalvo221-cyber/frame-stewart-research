"""Integer DP for the 84 medium-cover inequalities at slope 32.

The checked file contains nonnegative dual weights. Their origin (flow LP)
is immaterial. A state keeps the pole type, cumulative moves, and whether
the disk is required to be permanently on x starting at t1.
"""
from fractions import Fraction
from pathlib import Path

SPLIT = {3: 15, 4: 16, 5: 17, 6: 17, 7: 18, 8: 18, 9: 18}


def parameters(b, r):
    left = r < SPLIT[b]
    assert r == SPLIT[b] - int(left)
    t = (3 if left else 6) if b <= 6 else (1 if left else 3)
    allowance = 16*(20-r+t) if left else 32*t
    return t, allowance-(b+2)*{1: 1, 3: 5, 6: 17}[t]


def capacities(b, r):
    caps = {"n": 60-r}
    for i in range(1, b+2):
        values = {"X:16": 369, "X:8": 97, "X:2": 3,
                  "raw": 3 if i == b+1 else 4, "I": 1 if i == b+1 else 2,
                  "post:2": 6}
        if i >= 2:
            values.update({"U": 2, "W": 2, "prev:2": 6, "prev:3": 18,
                           "in:4": 16, "in:-2": 5})
        caps.update({f"{i}:{k}": v for k, v in values.items()})
    return caps


def mass(w, i, source_x, target_x, used, cost):
    """Weighted contributions of a single interval, excluding the count term."""
    def weight(label):
        return w.get(f"{i}:{label}", 0)

    paid = 0
    if target_x:
        for a in (2, 8, 16):
            paid += weight(f"X:{a}")*max(0, a-used-cost)
    elif cost == 1:
        paid += weight("post:2")
    if i > 1 and not source_x:
        if cost <= 3:
            paid += weight("prev:3")
        if cost == 1:
            paid += weight("prev:2")
        if target_x:
            paid += weight("in:4")*max(0, 4-cost)
            if cost == 2:
                paid += weight("in:-2")
    if cost == 1:
        if not source_x and not target_x:
            paid += weight("raw") + weight("I")
        elif i > 1:
            paid += weight("U" if source_x else "W")
    return paid


def audit(b, r, j, den, w):
    t, budget = parameters(b, r)
    caps = capacities(b, r)
    assert den > 0 and set(w) <= set(caps) and min(w.values()) > 0
    assert w.get("n", 0) <= 16*den
    for i in range(1, b+2):
        assert 2*w.get(f"{i}:I", 0) <= {1: 0, 3: 1, 6: 5}[t]*den
    bound = Fraction(sum(caps[key]*v for key, v in w.items()), den) - 369
    assert bound < budget + 1, (b, r, j, bound, budget)

    # A disk in the permanent class reaches x by t1, then makes no moves.
    for used in range(1, 16):
        paid = w.get("n", 0) + mass(w, 1, False, True, 0, used)
        paid += sum(mass(w, i, True, True, used, 0) for i in range(2, b+2))
        assert paid >= den*(16-used), ("permanent", b, r, j, used)

    # Any remaining disk moves in the minimum-height interval.
    table = {(False, 0): w.get("n", 0)}
    for i in range(1, b+2):
        new = {}
        for (source_x, used), value in table.items():
            for target_x in (False, True):
                for cost in range(16-used):
                    if cost == 0 and (not (source_x and target_x) or i == j+1):
                        continue
                    if cost == 1 and source_x and target_x:
                        continue
                    total = value+mass(w, i, source_x, target_x, used, cost)
                    key = target_x, used+cost
                    if key not in new or new[key] > total:
                        new[key] = total
        table = new
    for (_, q), paid in table.items():
        assert paid >= den*(16-q), (b, r, j, q, paid, den*(16-q))
    return bound


def load():
    filename = Path(__file__).with_name("middle_weights.txt")
    rows = {}
    for line in filename.read_text(encoding="ascii").splitlines():
        if not line or line.startswith("#"):
            continue
        header = line.split()
        b, r, j, den = map(int, header[:4])
        w = dict()
        for term in header[4:]:
            label, value = term.split("=")
            assert label not in w
            w[label] = int(value)
        assert (b, r, j) not in rows
        rows[b, r, j] = (den, w)
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    rows = load()
    for b, pivot in SPLIT.items():
        for r in (pivot-1, pivot):
            bounds = [audit(b, r, j, *rows.pop((b, r, j))) for j in range(1, b+1)]
            print(f"b={b} r={r} upper={max(bounds)} floor={max(bounds)//1}"
                  f" budget={parameters(b, r)[1]}")
    assert not rows
    print("Verified all 84 rows for n <= 61.")
