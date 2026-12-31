"""Remark 7 check: for odd n and a configuration with a line of symmetry through robot r_0,
is r_0 an *extremal* robot in the sense of Maiti et al. (arXiv 2602.11125, Eq. (2))?

Fixing robot r_i gives the uniform targets p^i_k = x_i + (k - i) d (Result 5, Bhattacharya
et al.); the cost is D_i = sum_k darc(x_k, p^i_k).  r_i is extremal if D_i = min_j D_j.
We test two readings of darc:
  'lifted'  : |x_k - p^i_k| in lifted coordinates (= |rho_i - rho_k|): the report's reading;
  'shortest': the shorter of the two arcs between the points (the usual arc distance).
Also exhibits an explicit counterexample for the 'shortest' reading if one exists.
"""
import random
from fractions import Fraction as F


def costs(x, mode):
    n = len(x)
    d = F(1, n)
    rho = [x[k] - k * d for k in range(n)]
    out = []
    for i in range(n):
        s = 0
        for k in range(n):
            delta = abs(rho[i] - rho[k])
            s += delta if mode == 'lifted' else min(delta % 1, 1 - delta % 1)
        out.append(s)
    return out


def mirror(n, rng, den):
    while True:
        a = sorted({F(rng.randrange(1, den), 2 * den) for _ in range((n - 1) // 2)})
        if len(a) == (n - 1) // 2:
            return [F(0)] + a + [1 - t for t in reversed(a)]


def main():
    rng = random.Random(3)
    for mode in ['lifted', 'shortest']:
        bad = 0
        example = None
        tot = 0
        for n in [3, 5, 7, 9, 11]:
            for _ in range(4000):
                x = mirror(n, rng, 1000)
                c = costs(x, mode)
                tot += 1
                if c[0] != min(c):
                    bad += 1
                    if example is None or n < len(example[0]):
                        example = (x, c)
        print(f'darc={mode}: axis robot NOT extremal in {bad}/{tot} mirror-symmetric odd-n starts')
        if example:
            x, c = example
            print('  smallest example: positions (L=1)', [str(t) for t in x])
            print('  costs D_i:', [str(t) for t in c])


if __name__ == '__main__':
    main()
