"""Five-peg distances for the last large disk's return in firstsolo.md."""
from collections import deque
from functools import lru_cache


def canon(state):
    # Y is fixed at zero. Relabel the other columns by first appearance.
    labels = {0: 0}
    return tuple(labels.setdefault(j, len(labels)) for j in state)


def moves(state):
    used = set()
    for k, p in enumerate(state):
        if p not in used:
            used.add(p)
            for q in range(5):
                if q not in used:
                    yield canon(state[:k]+(q,)+state[k+1:])
            if len(used) == 5:
                break


@lru_cache(None)
def distances(s):
    initial = (0,)*(s+1)
    out = {initial: 0}
    todo = deque([initial])
    while todo:
        pos = todo.popleft()
        for p in moves(pos):
            if p not in out:
                todo.append(p)
                out[p] = out[pos]+1
    return out


if __name__ == "__main__":
    for s in range(9):
        d = distances(s)
        e = distances(s-1)
        values = [k-e[p[:-1]] for p, k in d.items()
                  if 0 not in p and max(p) <= 3]
        print(s, len(d), len(values), max(values))
