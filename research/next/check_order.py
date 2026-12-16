"""Finite arithmetic for ordered.md. Python 3, standard library only."""
from collections import Counter
from itertools import product
from math import inf


def cost(parts, mode=0):
    """Minimum for each payable prefix; modes impose an extra restriction."""
    E, X = 0, inf
    values = []
    for i, size in enumerate(parts, 1):
        E, X = min(E, X) + size, min(E + 1, X + 2)
        if i == 1 and mode in (1, 2):
            X = 1 + mode
        if i == 2 and mode == 3:
            X = max(3, X)
        values.append(E)
    return values


def by_masks(parts, mode=0):
    """Enumerate all exposure choices independently of the recurrence."""
    least = inf
    for prefix in product((0, 1), repeat=len(parts) - 1):
        bits = prefix + (0,)
        weight = 0
        for i, (size, bit) in enumerate(zip(parts, bits)):
            if bit == 0:
                weight += size
            else:
                weight += 1 + (bits[i - 1] if i else 0)
                if i == 0 and mode in (1, 2):
                    weight += mode
                if i == 1 and mode == 3:
                    weight = max(weight, 3)
        least = min(least, weight)
    return least


def forced(parts, mode):
    return sum(bound > 6 for bound in cost(parts, mode))


def check():
    # E_i and X_i are both >= i. A seventh positive part is impossible.
    # Generate viable prefixes directly; all descendants of a failure fail.
    good = [()]
    for size in range(1, 7):
        for parent in [w for w in good if len(w) == size - 1]:
            for length in range(1, 7):
                word = parent + (length,)
                if cost(word)[-1] <= 6:
                    good.append(word)
    for word in good[1:]:
        for mode in range(4):
            if cost(word, mode)[-1] != by_masks(word, mode):
                raise ValueError(("recurrence mismatch", word, mode))

    cases = [word for word in good if sum(word) >= 12]
    print("viable prefixes including empty:", len(good))
    print("maximum sum:", max(map(sum, good)))
    print("prefixes with sum >= 12:", len(cases))
    print("first part histogram:", sorted(Counter(w[0] for w in cases).items()))
    unusual = []
    for word in cases:
        if word[0] == 1:
            if word[1] != 5 or forced(word, 3) < 2:
                raise ValueError(("second block", word))
            unusual.append(word)
        elif word[0] < 3:
            raise ValueError(("unexpected first part", word))
        elif forced(word, 1) == 0:
            if word[0] != 6 or forced(word, 2) < 2:
                raise ValueError(("two-move requirement", word))
            unusual.append(word)
    for w in unusual:
        print("".join(map(str, w)), "forced (1, 2, 3):",
              tuple(forced(w, j) for j in (1, 2, 3)))
    print("Checked all necessary implications.")


if __name__ == "__main__":
    check()
