"""Check the main-term estimate:  K_t = 2^(t-d) * Y * (1 + eps),  |eps| = O(d^2 2^-d)."""
import random
from fractions import Fraction as F

random.seed(2)
worst = 0.0
for _ in range(400):
    d = random.randint(8, 40)
    k = random.randint(1, 4)
    dig = [0] * d
    dig[0] = random.randint(1, 9)
    for p in random.sample(range(1, d), k - 1):
        dig[p] = random.randint(1, 9)
    S = sum(dig)
    Y = S - sum(F(a, 2 ** (j + 1)) for j, a in enumerate(dig))
    s = dig[:]
    while len(s) < 9 * d:
        s.append(sum(s[-d:]))
    for t in range(2 * d + 1, 9 * d):
        rel = abs(F(s[t]) / (2 ** (t - d) * Y) - 1)
        worst = max(worst, float(rel * 2 ** d / d ** 2))
print("max |eps| * 2^d / d^2 =", worst)
