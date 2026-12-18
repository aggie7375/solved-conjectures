"""Independent integer line counts, using primitive homogeneous coordinates."""
from itertools import combinations
from math import gcd

def line(p, q):
    (a, b), (c, d) = sorted((p, q))
    coeffs = (b - d, c - a, a*d - b*c)
    divisor = gcd(*coeffs)
    return tuple(x // divisor for x in coeffs)

points = [(j, 0) for j in range(1, 5)] + [(0, j) for j in range(1, 5)]
tuples = [points] + [points[:i] + [(0, 0)] + points[i+1:] for i in range(8)]
counts = [len({line(p, q) for p, q in combinations(X, 2) if p != q}) for X in tuples]
print(counts)
assert counts == [18] + [14]*8
assert 4*sum(counts[1:]) < 25*counts[0]
