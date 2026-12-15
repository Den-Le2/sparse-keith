"""Check Proposition 2.3 (0-indexed):  K_m = sum_{q=0}^{d} Q_q c_{m-q}  on random digit strings."""
import random


def seq(dig, length):
    s = dig[:]
    d = len(dig)
    while len(s) < length:
        s.append(sum(s[-d:]))
    return s


def c_coeffs(d, n_max):
    c = [1]
    for n in range(n_max):
        c.append(2 * c[n] - (c[n - d] if n >= d else 0))
    return c


random.seed(1)
ok = True
for _ in range(300):
    d = random.randint(2, 12)
    dig = [random.randint(1, 9)] + [random.choice([0, 0, random.randint(1, 9)]) for _ in range(d - 1)]
    S = sum(dig)
    Q = [dig[q] - 2 * (dig[q - 1] if q else 0) for q in range(d)] + [S - 2 * dig[-1]]
    K = seq(dig, 6 * d)
    c = c_coeffs(d, 6 * d)
    for m in range(6 * d):
        if K[m] != sum(Q[q] * c[m - q] for q in range(d + 1) if m >= q):
            ok = False
print("exact formula holds on all samples:", ok)
