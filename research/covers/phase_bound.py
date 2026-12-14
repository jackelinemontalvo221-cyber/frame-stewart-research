"""Finite four-peg lemma for the slope-eight five-peg bound.

Run python -B phase_bound.py. Requires only the Python standard library.
Does not import the exploratory script. Peg indices 0,1,2,3 = A,B,y,z.
A state is a tuple in increasing disk order, padded on the right by
unmoved, larger disks on A. A transition uses a three-peg Hanoi graph
on the first four disks off the omitted peg and at most one larger
disk. Its rank need not be five. See the proof for the jump case.
"""
from collections import deque
from functools import lru_cache
from itertools import product

MAX = 4 + 5 + 5 + 4


@lru_cache(None)
def graph_distances(alphabet, start):
    """BFS on the full ordinary three-peg graph, with unit edge lengths."""
    queue = deque([start])
    distance = {start: 0}
    while queue:
        state = queue.popleft()
        n = len(state)
        top = {peg: n for peg in alphabet}
        for idx in range(n - 1, -1, -1):
            top[state[idx]] = idx
        for src, dest in product(alphabet, repeat=2):
            idx = top[src]
            if idx < top[dest]:
                child = state[:idx] + (dest,) + state[idx+1:]
                if child not in distance:
                    distance[child] = distance[state] + 1
                    queue.append(child)
    assert len(distance) == 3 ** len(start)
    return distance


def stage(table, limit):
    """All possible omissions, including vacuous phases."""
    out = {}
    for blocked in range(4):
        alphabet = tuple(p for p in range(4) if p != blocked)
        for start, before in table.items():
            eligible = [i for i, p in enumerate(start) if p != blocked]
            ids = eligible[:limit]
            # A move of a disk of active rank j > 5 freezes ranks
            # 5,...,j-1 on the remaining peg. Retain a transition
            # for that possibility even if j is far below the top.
            if limit == 5 and len(eligible) > 5:
                pivot = start[eligible[4]]
                jump = next((i for i in eligible[5:] if start[i] != pivot), None)
                if jump is not None:
                    high = ids[:4]
                    other = next(p for p in alphabet if p not in (pivot, start[jump]))
                    at_pivot = (pivot,) * 4
                    gather = graph_distances(alphabet, at_pivot)
                    paid = before + gather[tuple(start[i] for i in high)] + 1
                    tmp = list(start)
                    tmp[jump] = other
                    for target, extra in gather.items():
                        for i, p in zip(high, target):
                            tmp[i] = p
                        child = tuple(tmp)
                        if paid + extra < out.get(child, 10**6):
                            out[child] = paid + extra
            current = list(start)
            local = tuple(start[i] for i in ids)
            for end, length in graph_distances(alphabet, local).items():
                for i, p in zip(ids, end):
                    current[i] = p
                child = tuple(current)
                candidate = before + length
                if candidate < out.get(child, 10**6):
                    out[child] = candidate
    return out


def finish(table):
    """Peg y stays fixed. For each possible actual disk count r,
    the last phase gathers the non-y disks onto peg z.
    Return minima both unrestricted and for a phase using <= 2 pegs.
    """
    costs = [None] * (MAX + 1)
    short = [None] * (MAX + 1)
    for state, prefix in table.items():
        first = MAX
        while first > 0 and state[first - 1] == 0:
            first -= 1
        active = [p for p in state[:first] if p != 2]
        if any(p != 3 for p in active[4:]):
            continue
        local = tuple(active[:4])
        for r in range(first, MAX + 1):
            if r != first:
                if len(local) >= 4:
                    break
                local += (0,)
            length = graph_distances((0, 1, 3), local)[(3,) * len(local)]
            val = prefix + length
            if costs[r] is None or val < costs[r]:
                costs[r] = val
            if length <= 1 and (short[r] is None or val < short[r]):
                short[r] = val
    return costs, short


def report(costs, profit_bound):
    profit = [None if val is None else 8*r-val for r, val in enumerate(costs)]
    print("  minimum lengths", costs)
    print("  max 8r - L    ", profit)
    maximum = max(x for x in profit if x is not None)
    print("  maximum =", maximum, flush=True)
    if maximum > profit_bound:
        raise ValueError((maximum, profit_bound))


def main():
    dp = {(0,) * MAX: 0}
    for number, limit in enumerate((4, 5, 5), 1):
        dp = stage(dp, limit)
        print("Pre-terminal phases", number, "states", len(dp), flush=True)
        general, short = finish(dp)
        report(general, 34 if number <= 2 else 44)
        if number == 3:
            print("Final phase using at most two pegs")
            report(short, 40)


if __name__ == "__main__":
    main()
