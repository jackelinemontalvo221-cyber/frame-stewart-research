"""Check the integer certificates in trajectory_weights.txt. Python 3.9+.

Example: python -B research/next/check_trajectories.py
No optimization package, numerical tolerance or network access is required.
"""

from fractions import Fraction
from pathlib import Path


# (Number of observed cuts, strict upper bound on Omega - 97 - E).
CASES = ((3, 24), (4, 19), (5, 14), (6, 9), (7, 6), (8, 4), (12, 1))


def trajectories(segments, x=(False,), moves=(), budget=7):
    """x[0] is H, x[1:s+1] are observed cuts, x[s+1] is the endpoint."""
    if not segments:
        yield x, moves
        return
    for inside in (False, True):
        for count in range(budget + 1):
            if count == 0 and not (x[-1] and inside):
                continue
            if count == 1 and x[-1] and inside:
                continue
            yield from trajectories(
                segments - 1, x + (inside,), moves + (count,), budget - count
            )


def column(s, x, moves):
    """Resource entries for a disk, followed separately by its contribution."""
    p = 0
    inverse8, inverse4 = [], []
    out, into, external = [], [], []
    for i, count in enumerate(moves, 1):
        p += count
        inverse8.append((8 - p) * x[i])
        inverse4.append(max(0, 4 - p) * x[i])
        direct = count == 1
        if i > 1:
            out.append(int(direct and x[i - 1] and not x[i]))
            into.append(int(direct and not x[i - 1] and x[i]))
        external.append(int(direct and not x[i - 1] and not x[i]))
    extra = [external[0] + external[2], external[1]] if s == 3 else []
    return inverse8 + inverse4 + [1] + out + into + external + extra, 8 - p


def limits(s):
    extra = [4, 2] if s == 3 else []
    return ([97] * (s + 1) + [21] * (s + 1) + [34]
            + [2] * (2 * s) + [4] * s + [3] + extra)


def read_certificates():
    rows = {}
    filename = Path(__file__).with_name("trajectory_weights.txt")
    for line in filename.read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        s, j, denominator, *weights = map(int, line.split())
        if (s, j) in rows or denominator <= 0 or min(weights) < 0:
            raise ValueError((s, j, "bad certificate"))
        if len(weights) != len(limits(s)):
            raise ValueError((s, j, "bad dimension"))
        if s == 3 and sum(weights[-2:]) > denominator:
            raise ValueError("coefficient of E exceeds one")
        rows[s, j] = denominator, weights
    if set(rows) != {(s, j) for s, _ in CASES for j in range(1, s + 1)}:
        raise ValueError("incorrect case list")
    return rows


def dot(a, b):
    if len(a) != len(b):
        raise ValueError("dot product dimension mismatch")
    return sum(i * j for i, j in zip(a, b))


def check():
    rows = read_certificates()
    for s, upper in CASES:
        bounds = []
        for j in range(1, s + 1):
            denominator, weights = rows[s, j]
            bound = Fraction(dot(limits(s), weights), denominator) - 97
            if bound >= upper:
                raise ValueError((s, j, bound, upper))
            bounds.append(bound)

        total = checked = 0
        for x, moves in trajectories(s + 1):
            total += 1
            a, reward = column(s, x, moves)
            permanent = x[1] and not any(moves[1:])
            for j in range(1, s + 1):
                # moves[j] is the count from cut j to the following state.
                if x[j] and moves[j] == 0 and not permanent:
                    continue
                denominator, weights = rows[s, j]
                if dot(weights, a) < denominator * reward:
                    raise ValueError((s, j, x, moves))
                checked += 1
        print(f"s={s:2}  trajectories={total:5}  checks={checked:6}  "
              f"max={max(bounds)} < {upper}")


if __name__ == "__main__":
    check()
