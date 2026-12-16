"""Exact arithmetic for the five-peg finite reduction. No enumeration of N_* disks."""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O.")


def b4(t):
    return comb(t+1, 2)


def b5(t):
    return comb(t+2, 3)


def costs(p, n):
    # Sum slope multiplicities, independently of the endpoint expressions.
    t = r = 0
    while n:
        m = min(n, comb(t+p-3, p-3))
        r += m << t
        n -= m
        t += 1
    return r


def log_upper(x):
    # log(x)=2 atanh(y), remainder bounded by a geometric series.
    assert x >= 1
    y = Q(x-1, x+1)
    return 2*(sum(y**j/j for j in range(1, 41, 2)) + y**41/(41*(1-y*y)))


# Endpoint tests of the low-coverage allocation bound.
diffs = []
for t in range(1, 12):
    m = b4((t+1)//2)
    v = sum(2*costs(4, j)+1 for j in range(m))
    diffs.append(min(9*m*2**(k-1)-costs(5, b5(k))-v for k in (t, t+1)))
assert diffs == [7, 4, 66, 70, 445, 573, 2641, 3793, 14498, 20898, 75216]

# Integral comparisons in the two papers.
at_45 = 8*log_upper(Q(9, 4))/512
at_4375 = Q(5, 256)*Q(4, 59)+at_45
assert at_4375 < Q(9, 640)
assert 17*at_4375 < Q(24, 100)
assert 17*8*log_upper(Q(20, 9))/1024 < Q(12, 100)
assert 17*8*log_upper(Q(16, 7))/128 < Q(95, 100)
for w, lim in [(Q(71, 2), Q(275, 10000)), (33, Q(34, 1000)), (32, Q(37, 1000))]:
    assert (log_upper(Q(14, w-22))+log_upper(Q(16, 7)))/32 < lim

# Dyadic endpoints of the envelope, where x is between 1/64 and 1/4.
for u in range(3, 8):
    x = Q(1, 2**(u-1))
    g = b4(u+2)-2
    disc = 2*b4(u)-x*costs(4, b4(u))

    def charge(k):
        j = Q(costs(4, k+2)-1, 4) if k else 0
        return disc+3*x*j/4-k

    assert charge(g-1) >= charge(g) <= charge(g+1)
    assert charge(g) == Q(u*u-4*u+5, 2)-x
    assert charge(g) >= (Q(3, 4) if u == 3 else Q(19, 8))

# Derive the four payments straight from the recurrence, also checking the
# multiplicity formula above for the disk range needed in the table.
fs = [2**n-1 for n in range(228)]
for p in (4, 5):
    old, fs = fs, [0]
    for n in range(1, len(old)):
        fs.append(min(2*fs[i]+old[n-i] for i in range(n)))
        assert fs[n] == costs(p, n)

for den, c, m, payments, upper, required in (
        (2, 30, 114, 1150, 388, Q(1, 2)),
        (4, 34, 160, 2622, 500, Q(1, 2)),
        (8, 40, 216, 6014, 673, Q(3, 4)),
        (64, 46, 452, 54270, 1193, Q(19, 8))):
    assert fs[m//2+1]-1 == payments > 18*den*c
    bound = Q(2*c, 232)+(1+Q(2, 232))*Q(m*c, b4(231)-m)
    assert bound < Q(upper, 1000) <= required
    print("x >=", Q(1, den), "allocation error <=", bound, "below", required)

a = 256
k = b5(a+2)-1
n = b5(a+8)
s = 2**a
assert n == 3_101_560 and 2*costs(5, b5(232)) < 2**249
assert n-k <= 3*(a+8)**2+1
assert (costs(5, k+1)-1)//2 == s*(a*a+3*a+4)-1
assert costs(5, n) > 27*s*(4*(a+8)**2+2) > 27*(s*(n-k)+(costs(5, k+1)-1)//2)
print("Conditional cutoff", n, "from index", a, "verified. No finite premise assumed true.")
