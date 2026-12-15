"""Find all d-digit Keith numbers by meet-in-the-middle on the linear equations
sum_j (v_{m,j} - 10^{d-1-j}) a_j = 0.  Cost ~ 10^(d/2) per equation.

Usage: python3 keith_search.py 14      # all Keith numbers with 2..14 digits
"""
import sys
import time
from collections import defaultdict

import numpy as np

from keith_common import coefficient_rows, is_keith


def half_sums(coefs, first_nonzero):
    sums = np.zeros(1, dtype=np.int64)
    for j, c in enumerate(coefs):
        lo = 1 if (first_nonzero and j == 0) else 0
        digs = np.arange(lo, 10, dtype=np.int64)
        sums = (sums[:, None] + c * digs[None, :]).ravel()
    return sums


def decode(idx, k, first_nonzero):
    out = []
    for j in reversed(range(k)):
        base = 9 if (first_nonzero and j == 0) else 10
        out.append(idx % base + (1 if (first_nonzero and j == 0) else 0))
        idx //= base
    return out[::-1]


def keith_numbers(d):
    found = set()
    h = d // 2
    for c in coefficient_rows(d):
        left = half_sums(c[:h], True)
        right = -half_sums(c[h:], False)
        common = np.intersect1d(left, right)
        if common.size == 0:
            continue
        li = np.nonzero(np.isin(left, common))[0]
        ri = np.nonzero(np.isin(right, common))[0]
        rmap = defaultdict(list)
        for i in ri:
            rmap[int(right[i])].append(i)
        for i in li:
            for j in rmap[int(left[i])]:
                n = int("".join(map(str, decode(int(i), h, True) + decode(int(j), d - h, False))))
                if is_keith(n):
                    found.add(n)
    return sorted(found)


if __name__ == "__main__":
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    for d in range(2, dmax + 1):
        t = time.time()
        f = keith_numbers(d)
        print(d, len(f), f"{time.time() - t:.2f}s", f, flush=True)
