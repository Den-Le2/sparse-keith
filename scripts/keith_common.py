"""Shared helpers for Keith-number computations (decimal, 0-indexed digits)."""


def is_keith(n: int) -> bool:
    """Return True if n (>= 10) is a Keith number."""
    s = list(map(int, str(n)))
    d = len(s)
    if d < 2:
        return False
    while s[-1] < n:
        s.append(sum(s[-d:]))
    return s[-1] == n


def coefficient_rows(d: int):
    """For each index m at which a d-digit Keith sequence can reach d-digit values,
    yield the integer vector c with K_m - N = sum_j c[j] * a_j  (digits a_0..a_{d-1})."""
    w = [10 ** (d - 1 - i) for i in range(d)]
    vecs = [[int(j == i) for j in range(d)] for i in range(d)]
    lo, hi = 10 ** (d - 1), 10 ** d - 1
    while True:
        v = [sum(vecs[-k][i] for k in range(1, d + 1)) for i in range(d)]
        vecs.append(v)
        if 9 * sum(v) < lo:
            continue
        if v[0] > hi:
            break
        yield [v[i] - w[i] for i in range(d)]
