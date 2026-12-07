"""Verify the explicit 60-cell mask using Python's integer arithmetic alone."""

from collections import Counter
from math import gcd


def main():
    first = [x for x in range(900) if x % 4 < 2 and x % 9 < 3 and x % 25 % 5 == 0]
    second = [x for x in range(900) if x % 4 % 2 == 0 and x % 9 % 3 == 0 and x % 25 < 5]
    mask = sorted([2 * x for x in first] + [2 * x + 1 for x in second])
    assert len(set(mask)) == 60 and len(first) == len(second) == 30
    table = {1: 10, 2: 10, 3: 8, 4: 10, 9: 8, 15: 12, 30: 45, 60: 45,
             75: 12, 90: 60, 900: 240}
    original = [table.get(gcd(z, 900), 0) for z in range(900)]
    doubled = [0 if z % 2 else original[z // 2] for z in range(1800)]
    assert min(doubled) == 0 and doubled[0] == 240
    for sites, weights in [(first, original), (second, original), (mask, doubled)]:
        rows = [sum(weights[(x - a) % len(weights)] for a in sites)
                for x in range(len(weights))]
        assert set(rows) == {240}
        print(f"{len(sites)} sites; all {len(rows)} integer row sums equal 240")
    assert Counter(a % 4 for a in first) == {0: 15, 1: 15}
    assert Counter(a % 4 for a in second) == {0: 15, 2: 15}
    print("C900 masks have 15 sites in the classes (0,1) and (0,2) modulo four.")
    order = 3
    while 2 * (order // 3) <= max(mask):
        counts = Counter(a % order for a in mask)
        q = order // 3
        # Divisibility by 1+X^q+X^(2q) requires equal coefficient triples.
        bad = next(r for r in range(q)
                   if len({counts[r], counts[r + q], counts[r + 2 * q]}) > 1)
        print(f"order {order}, residue {bad}, counts "
              f"{tuple(counts[bad + k*q] for k in range(3))}")
        order *= 3
    print(f"remaining cyclotomic degrees at least {2*(order//3)}; mask degree {max(mask)}")


if __name__ == "__main__":
    main()
