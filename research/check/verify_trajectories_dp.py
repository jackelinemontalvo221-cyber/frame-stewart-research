"""Independently check the minimum marginal slack of each integer certificate.

The DP charges a trajectory one segment at a time, coalescing all prefixes
with the same current peg type, spent budget and two Boolean flags. It does
not enumerate the single-disk paths in check_trajectories.py.
"""
from pathlib import Path


def inspect(s, j, den, w):
    n = s + 1
    inv8, inv4 = w[:n], w[n:2*n]
    size, *rows = w[2*n:]
    out, into = [0] + rows[:s], [0] + rows[s:2*s]
    other, amend = rows[2*s:2*s+n], rows[2*s+n:]
    assert len(other) == n and len(amend) == (2 if s == 3 else 0)
    assert min(w) >= 0 and den > 0 and sum(amend) <= den
    bound = 97*sum(inv8) + 21*sum(inv4) + 34*size + 2*sum(out+into)
    bound += 4*sum(other[:-1]) + 3*other[-1]
    if s == 3:
        a, b = amend
        bound += 4*a + 2*b
        other[0] += a
        other[2] += a
        other[1] += b
    threshold = {3: 23, 4: 18, 5: 13, 6: 8, 7: 7, 8: 3, 12: 0}
    assert bound < den*(98 + threshold[s])
    # The last two flags mean possible permanence and required permanence.
    state = {(0, 0, False, False): size - 8*den}
    for i in range(n):
        next_state = {}
        for (old, used, stable, needed), paid in state.items():
            for new in (0, 1):
                for now in range(used, 8):
                    moves = now - used
                    if moves == 1 and old and new:
                        continue
                    if moves == 0 and not (old and new):
                        continue
                    stays = bool(new) if i == 0 else stable and moves == 0
                    requires = needed or (i == j and moves == 0)
                    if requires and not stays:
                        continue
                    value = paid + moves*den
                    if new:
                        value += inv8[i]*(8-now) + inv4[i]*max(0, 4-now)
                    if moves == 1:
                        value += out[i] if old else into[i] if new else other[i]
                    key = new, now, stays, requires
                    if key not in next_state or value < next_state[key]:
                        next_state[key] = value
        state = next_state
    assert min(state.values()) >= 0, (s, j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    data = Path(__file__).resolve().parents[1] / "next" / "trajectory_weights.txt"
    verified = set()
    for line in data.read_text(encoding="ascii").splitlines():
        if line.strip() and not line.startswith("#"):
            s, j, den, *w = map(int, line.split())
            assert (s, j) not in verified
            inspect(s, j, den, w)
            verified.add((s, j))
    assert verified == {(s, j) for s in (3, 4, 5, 6, 7, 8, 12) for j in range(1, s+1)}
    print(f"DP cross-check passed for all {len(verified)} certificates.")
