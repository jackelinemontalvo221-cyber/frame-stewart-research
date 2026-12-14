"""Relaxed search for short four-peg words lacking several cover intervals.

A=0 is the source, B=1 the other forbidden terminal peg. By symmetry
the first permanent release of the two allowed pegs is peg 2.
The first j phases each omit some peg. In a final phase peg 2 is
unavailable. In each phase, at most the smallest five disks off the
omitted peg may move, by the seven-move cap. This is a relaxation.
"""
from collections import deque
from functools import lru_cache
from itertools import product
import argparse


@lru_cache(None)
def distances(source):
    """Three-peg BFS on a tuple of at most five disk positions."""
    dist = {source: 0}
    todo = deque([source])
    while todo:
        state = todo.popleft()
        next_distance = dist[state] + 1
        seen = set()
        for i, x in enumerate(state):
            if x in seen:
                continue
            seen.add(x)
            for y in range(3):
                if y in seen:
                    continue
                child = state[:i] + (y,) + state[i + 1:]
                if child not in dist:
                    dist[child] = next_distance
                    todo.append(child)
            if len(seen) == 3:
                break
    return tuple(dist.items())


def phase(states, omissions, bound, last=False, keep=False):
    result = {}
    for excluded in omissions:
        alphabet = [x for x in range(4) if x != excluded]
        if last:
            assert excluded == 2
        for state, (cost, path) in states.items():
            indices = [i for i, x in enumerate(state) if x != excluded][:5]
            if last and indices and any(x < 2 for x in state[indices[-1]+1:]):
                continue
            start = tuple(alphabet.index(state[i]) for i in indices)
            outcomes = distances(start)
            if last:
                target = (2,) * len(start)
                outcomes = ((target, dict(outcomes)[target]),)
            tmp = list(state)
            for end, length in outcomes:
                if cost + length > bound:
                    break
                for i, y in zip(indices, end):
                    tmp[i] = alphabet[y]
                nxt = tuple(tmp)
                old = result.get(nxt)
                if old is None or old[0] > cost + length:
                    history = path + [(excluded, nxt, length)] if keep else []
                    result[nxt] = cost + length, history
    return result


def relaxed(n, blocks, bound, keep=False, verbose=False):
    states = {(0,) * n: (0, [])}
    for j in range(blocks):
        states = phase(states, range(4), bound, keep=keep)
        if verbose:
            print('block', j + 1, len(states), flush=True)
    return phase(states, [2], bound, last=True, keep=keep)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--blocks', type=int, default=3)
    parser.add_argument('--lo', type=int, default=5)
    parser.add_argument('--hi', type=int, default=12)
    parser.add_argument('--keep', action='store_true')
    parser.add_argument('--verbose', action='store_true')
    args = parser.parse_args()
    for n in range(args.lo, args.hi + 1):
        ans = relaxed(n, args.blocks, 7*n, args.keep, args.verbose)
        cost, path = min(ans.values(), default=(None, []))
        print(n, cost, 'excess', None if cost is None else cost-8*n+48, flush=True)
        for peg, config, delta in path:
            print(peg, ''.join(map(str, config)), delta)
