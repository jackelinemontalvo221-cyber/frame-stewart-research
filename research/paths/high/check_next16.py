"""Check the arithmetic in next16.md, with no shortest-path enumeration."""
from itertools import product
from check_all8 import alpha, gamma, phi


def costs():
    count = 0
    for u, v, w in product(range(35, 40), range(15, 22), (5, 6)):
        k = v + w + 1
        assert 21 <= k <= 28
        assert alpha(5, u + k) == phi(5, u) + alpha(4, k)
        assert alpha(4, k) == phi(4, v) + phi(3, w) + 1
        assert gamma(5, u + k) == alpha(5, u) + gamma(4, k)
        assert gamma(5, 35 + v) == alpha(5, 35) + gamma(4, v)
        assert gamma(5, u + k) - gamma(5, u + k - 1) <= 16
        assert alpha(4, v + 1) - alpha(4, v) >= 16
        if u > 35:
            assert alpha(5, u) - alpha(5, u - 1) == 16
        for h in range(1, u):
            assert alpha(5, u) - alpha(5, u - h) <= min(16*h, 8*h+32)
            assert gamma(4, k+h) - gamma(4, k) >= 16*h
        count += 1
    print(f"Checked {count} triples and associated increments.")


def lower():
    assert min(max(15+c, 47-3*c) for c in range(1, 9)) == 23
    for j in range(4):
        for v in range(1, j + 1):
            for d in range(1, j + 1):
                for w in range(j - v, j + 1):
                    if d + 1 + w <= j:
                        assert 15 - d + v >= 16
    r = 19
    for i in range(15, 1, -1):
        gains = []
        for h in range(1, 39):
            for n in range(h + 1):
                if i >= 3:
                    D = 3*h - min(2, n)
                    if i >= 4:
                        D += max(0, h-n-2)
                else:
                    D = 2*h
                upper = min(16*h, 8*h+32) - h - D
                if upper >= r:
                    gains.append(max(h+n, 2*h-4))
        target = -((2 - r) // 11) if i > 5 else {5: 6, 4: 8, 3: 12, 2: 14}[i]
        assert min(gains) >= target
        print(f"r{i} >= {r}, step >= {target}, r{i-1} >= {r + target}")
        r += target
    assert r == 89
    h = min(i for i in range(1, 39) if 32 + 6*i >= r)
    print(f"h1 >= {h}, B1 >= {r + h}")
    return r + h


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enabled.")
    costs()
    bound = lower()
    upper = max(alpha(5, u) - gamma(5, u + 3) + 3 for u in range(35, 40))
    print(f"B1 <= {upper}")
    assert bound == 99 > upper == 97
