"""Exhaustive search for Keith numbers with at most K nonzero digits and up to D digits.
With few nonzero digits the linear equation has few unknowns and is solved exactly.

Usage: python3 sparse_search.py 45 3     # <= 3 nonzero digits, up to 45 digits
"""
import itertools
import sys

from keith_common import coefficient_rows, is_keith


def sparse_keith(d, kmax):
    rows = list(coefficient_rows(d))
    found = set()
    for k in range(1, kmax + 1):
        for rest in itertools.combinations(range(1, d), k - 1):
            pos = (0,) + rest
            for c in rows:
                cc = [c[p] for p in pos]
                for vals in itertools.product(range(1, 10), repeat=k - 1):
                    s = sum(x * y for x, y in zip(cc[:-1], vals))
                    if cc[-1] == 0:
                        cand = range(1, 10) if s == 0 else []
                    else:
                        cand = [-s // cc[-1]] if s % cc[-1] == 0 else []
                    for a in cand:
                        if 1 <= a <= 9:
                            dig = [0] * d
                            for p, x in zip(pos, list(vals) + [a]):
                                dig[p] = x
                            n = int("".join(map(str, dig)))
                            if is_keith(n):
                                found.add(n)
    return sorted(found)


if __name__ == "__main__":
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    for d in range(2, D + 1):
        print(d, sparse_keith(d, K), flush=True)
