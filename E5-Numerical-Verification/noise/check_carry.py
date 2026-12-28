#!/usr/bin/env python3
"""Verify the single-bootstrap overflow bounds in Appendix H.5.

The input rows.csv counts squared row norms for the fixed Group II key
at seed 2. The bounds use the input assumptions of Appendix D.4.
All four rows are rounded upwards to three decimal places in percent.
"""
import csv
from fractions import Fraction as F
from math import comb, factorial, isqrt
from pathlib import Path

N = comb(74, 3)
Q0 = 2**46 + 15
C = F(134512, 100000)
S = 2**128  # integer units per real unit
STEPS = 46  # B = 2**STEPS in the elementary exponential bounds


def ceildiv(a, b):
    return -(-a // b)


def pi_bounds():
    """Machin's formula, using adjacent partial sums of arctan(1/n)."""
    def partial(n, count):
        return sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(count))
    return (16*partial(5, 32) - 4*partial(239, 9),
            16*partial(5, 33) - 4*partial(239, 8))


PI_LO, PI_HI = pi_bounds()
assert 3 < PI_LO < PI_HI < 4


def check_comparison_constant():
    """HTW Theorem 1. A lower tangent to C Pr(|Z| > sqrt(3)t) - 1 + t."""
    t = F(642909, 10**6)
    z = 3*t*t/2
    assert 0 < z < 1
    # Even truncations bound exp(-z) and its integral from above.
    terms = [(-z)**k / factorial(k) for k in range(14)]
    intensity_upper = F(13819766, 10**7)
    assert intensity_upper**2 * PI_LO > 6
    integral_upper = t * sum(terms[k]/(2*k+1) for k in range(13))
    exp_upper, exp_lower = sum(terms[:13]), sum(terms)
    left = integral_upper - t*exp_lower
    right = integral_upper + (1-t)*exp_upper
    assert 0 < left < right
    assert C-1-C*intensity_upper*left > F(4, 10**7)
    assert C-C*intensity_upper*right > F(4, 10**7)


def root_floor(n, d):
    """Floor of S sqrt(n/d), for positive integers n,d."""
    return isqrt(n*S*S//d)


def exp_minus(n, d):
    """Enclose S exp(-n/d) for 0 <= n/d < B, using repeated squaring."""
    b = 1 << STEPS
    assert 0 <= n < b*d
    # (1-x/B)^B <= exp(-x) <= (1+x/B)^(-B).
    lo = S - ceildiv(n*S, b*d)
    hi = ceildiv(b*d*S, b*d+n)
    for _ in range(STEPS):
        lo = lo*lo // S
        hi = ceildiv(hi*hi, S)
    return lo, hi


def mills(x):
    """Enclose S times the normal Mills ratio at the positive point x/S.

    For I_j = integral_0^infinity u^j exp(-x u/S-u^2/2) du, the ratios
    r_j = I_j/I_(j-1) satisfy r_j=j/(x/S+r_(j+1)). The required integral
    I_0 is 1/(x/S+r_1). Use 0 <= r_25 <= 25S/x and monotonicity.
    """
    assert x > 0
    lo, hi = 0, ceildiv(25*S*S, x)
    for j in range(24, 0, -1):
        lo, hi = j*S*S//(x+hi), ceildiv(j*S*S, x+lo)
    return S*S//(x+hi), ceildiv(S*S, x+lo)


SQRT_LO = root_floor(2*PI_HI.denominator, PI_HI.numerator)
SQRT_HI = root_floor(2*PI_LO.denominator, PI_LO.numerator) + 1
SHIFT = root_floor(3*N, Q0*Q0)


def normal_term(a, j, eight_c):
    """Enclose S C Pr(|Z| > x) using positive rational bounds."""
    # x=sqrt(12/a)*(j+1-eight_c/8) - sqrt(3N)/q_0.
    r = root_floor(12*(8*(j+1)-eight_c)**2, 64*a)
    lower, upper = r-SHIFT-1, r-SHIFT+1
    assert lower > 0
    e_lo = exp_minus(upper*upper, 2*S*S)[0]
    e_hi = exp_minus(lower*lower, 2*S*S)[1]
    # sqrt(2/pi) exp(-x^2/2) I_0(x) is the two-sided tail.
    den = S*S*C.denominator
    return (C.numerator*SQRT_LO*e_lo*mills(upper)[0] // den,
            ceildiv(C.numerator*SQRT_HI*e_hi*mills(lower)[1], den))


def moment_bound(rows, j):
    """Exact sum of the per-row minimum through moment 20."""
    d = 12*(8*(j+1)-25)**2
    weights = [1]
    for i in range(1,11):
        weights.append(weights[-1]*(2*i-1))
    total = 0
    for a, count in rows:
        if not a:
            continue
        total += count * min(weights[i]*(64*a)**i*d**(10-i) for i in range(11))
    return F(total, d**10)


def report(rows, j):
    row_lo = row_hi = 0
    orig_lo = orig_hi = new_lo = new_hi = any_lo = any_hi = 0
    for a, count in rows:
        if a == 0:
            continue
        l, h = exp_minus(6*(8*j-25)**2,64*a)
        orig_lo += 2*count*l
        orig_hi += 2*count*h
        l, h = exp_minus(6*(8*j-17)**2,64*a)  # d_J = J + 1 - 25/8
        row_lo += 2*count*l
        row_hi += 2*count*h
        l, h = normal_term(a,j,25)
        new_lo += count*l
        new_hi += count*h
        l, h = normal_term(a,j,48)
        any_lo += count*l
        any_hi += count*h

    row_up = {800:5312,850:2139}[j]
    assert ceildiv(100000*row_lo, S) == ceildiv(100000*row_hi, S) == row_up
    # Also check the exponential estimate before the integer adjustment.
    upper = {800:5409,850:2179}[j]
    assert ceildiv(100000*orig_lo, S) == ceildiv(100000*orig_hi, S) == upper
    old_bp, new_per100k = {800:(541,718),850:(218,279)}[j]
    assert (2*old_bp-1)*S < orig_lo*20000 <= orig_hi*20000 < (2*old_bp+1)*S
    assert (new_per100k-1)*S < new_lo*100000 <= new_hi*100000 < new_per100k*S
    assert orig_lo > 7*new_hi
    overflow = {800:757,850:295}[j]
    assert (overflow-1)*S < any_lo*100000 <= any_hi*100000 < overflow*S
    return tuple(ceildiv(100000 * hi, S) for hi in (row_hi, new_hi, any_hi))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to retain all checks.")
    assert 1+4**3*factorial(3)**2*128*74**3 == 119505420289 < Q0
    check_comparison_constant()
    path = Path(__file__).resolve().with_name("rows.csv")
    with path.open(newline="") as f:
        records = csv.reader(f)
        assert next(records) == ["squared_norm","count"]
        rows = [(int(a),int(multiplicity)) for a,multiplicity in records]
    assert sum(h for _,h in rows)==N and len(rows)==52047
    assert all(a>=0 and h>0 for a,h in rows)
    assert [a for a,_ in rows]==sorted({a for a,_ in rows})
    assert rows[-1][0]==672994
    print(f"Group II, seed 2   N={N}   q_0={Q0}   C={C}")
    columns = []
    for j in (800,850):
        bound = moment_bound(rows, j)
        numerator = {800:3883210219149, 850:1583353784939}[j]
        assert numerator <= 10**14 * bound < numerator+1
        per100k = ceildiv(100000 * bound.numerator, bound.denominator)
        assert per100k == {800: 3884, 850: 1584}[j]
        exponential, joint, marginal = report(rows, j)
        columns.append((exponential, per100k, joint, marginal))
    print(f"{'Event':<12}{'Row bound':<18}  J=800   J=850")
    labels = (("V and H_J", "Exponential"), ("V and H_J", "Moments, r=10"),
              ("V and H_J", "Comparison"), ("H_J", "Comparison"))
    for (event, name), values in zip(labels, zip(*columns)):
        percentages = [f"{v//1000}.{v%1000:03d}%" for v in values]
        print(f"{event:<12}{name:<18}{percentages[0]:>7}{percentages[1]:>8}")
    print("Appendix H.5: all eight upper bounds verified.")


if __name__ == "__main__":
    main()
