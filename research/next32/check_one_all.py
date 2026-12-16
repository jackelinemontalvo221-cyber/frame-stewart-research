"""Integer verification for the one-cover slope 32 bound, one-all.md.
Run with python -B research/next32/check_one_all.py.
"""
from check_zero_all import V, TAU, INF, first_empty


def suffix_bounds(k, cap):
    # Middle block, starting at the last observation and going backwards.
    possible = []
    for i in range(k+1):
        for g in range(k-i+1):
            w = k-i-g
            lower = V[i] + V[w]
            upper = cap - V[g] - V[i] - V[w]
            if lower <= upper:
                possible.append((i, lower, upper))

    suffix = {i: INF for i in range(k+1)}
    for i, lower, upper in possible:
        suffix[i] = min(suffix[i], lower)

    while min(suffix.values()) < INF:
        yield min(suffix.values())
        current = {i: INF for i in suffix}
        for i, lower, upper in possible:
            best = max(lower, min(cost + TAU[i][j] for j, cost in suffix.items()))
            if best <= upper:
                current[i] = min(current[i], best)
        suffix = current


def check():
    for r, length, bound in ((8, 23, 7), (9, 39, 10), (10, 60, 15)):
        for k in range(62-r, 56):
            cap = 31+32*r-16*(55-k)-length-1
            if cap >= 8*k-132:
                raise ValueError("case without stationary disks")
            trace = []
            for d, suffix in enumerate(suffix_bounds(k, cap), 1):
                if d+4 > bound:
                    raise ValueError(("middle block too long", r, k, d))
                _, empty = first_empty(k, cap-suffix, bound-d-3)
                first = empty+3
                if first+d > bound:
                    raise ValueError(("combined length", r, k, d, first))
                trace.append((suffix, first))
            print(f"r={r}, k={k}, cap={cap}, "
                  f"max_total={max((i+u for i, (_, u) in enumerate(trace, 1)), default=0)}, "
                  f"pairs={trace}")


if __name__ == "__main__":
    check()
