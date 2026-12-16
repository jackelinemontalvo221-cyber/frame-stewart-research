"""Exact certificate for b=3, r=13, no upper bound on n."""
from pathlib import Path
from check_two_66 import DEN, verify


def cases():
    for i in range(4):
        p = [5]*4 + [1]
        p[i] = 1
        yield tuple(p), 135
        if i:
            p = [1]*4 + [7]
            p[i] = 7
            yield tuple(p), 135
            p[0], p[i] = 5, 5
            yield tuple(p), 135
        for j in range(1, 4):
            if i == j:
                continue
            p = [1]*5
            p[i], p[j] = 5, 7
            if (i, j) == (0, 1):
                yield tuple(p), 136
                p[2] = p[3] = 3
            yield tuple(p), 135


def check():
    data = {}
    path = Path(__file__).with_name("three13_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        code, plan, split, *terms = line.split()
        p = tuple(map(int, code))
        obs = tuple(tuple(map(int, x)) if x != "0" else () for x in plan.split("-"))
        w = {}
        for term in terms:
            key, value = term.split("=")
            if key in w:
                raise ValueError(key)
            w[key] = int(value)
        f, a = verify(p, obs, int(split), w)
        z = data.setdefault((p, obs), {})
        if int(split) in z:
            raise ValueError("duplicate split")
        z[int(split)] = f+55*a
    bounds = {}
    for (p, obs), z in data.items():
        if set(z) not in ({0}, set(range(1, sum(map(len, obs))+1))):
            raise ValueError(("incomplete", p))
        bounds[p] = max(z.values())
    if set(bounds) != {p for p, _ in cases()}:
        raise ValueError("missing length pattern")
    gap = min((370+budget)*DEN-bounds[p] for p, budget in cases())
    if gap <= 0:
        raise ValueError(gap)
    print(f"r=13, groups={len(bounds)}, rows={sum(map(len, data.values()))}, "
          f"minimum margin={gap}/{DEN}")


if __name__ == "__main__":
    check()
