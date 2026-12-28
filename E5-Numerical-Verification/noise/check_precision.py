"""Check the sampler variance from Appendix C.2.

Additional checks cover six squarings and an illustrative precision budget.
The row counts for this example are verified by check_real_rows.py.
"""
from fractions import Fraction as F
from math import factorial
from check_carry import PI_LO, PI_HI, S, exp_minus


def primitive(x):
    """Integrate exp(-y^2/(2 sigma^2)) from 0 to x, with rational endpoints."""
    sigma = F(16, 5)
    z = -x*x/(2*sigma*sigma)
    # The degree-109 and degree-110 Taylor remainders have opposite signs.
    low = sum(x*z**i/(factorial(i)*(2*i+1)) for i in range(110))
    return low, low + x*z**110/(factorial(110)*221)


def rounded_normal():
    endpoint = F(96, 5)
    cuts = [F(0)] + [F(2*j+1, 2) for j in range(19)] + [endpoint]
    bins = [primitive(x) for x in cuts]
    zlo, zhi = bins[-1]
    assert 0 < zlo <= zhi
    masses = [(max(F(0), (b[0]-a[1])/zhi), (b[1]-a[0])/zlo)
              for a, b in zip(bins, bins[1:])]
    assert len(masses) == 20 and all(0 < lo <= hi for lo, hi in masses)
    vlo, vhi = [sum(j*j*m[k] for j, m in enumerate(masses)) for k in [0, 1]]
    assert F('10.32333259') < vlo <= vhi < F('10.32333260')
    bound = vlo
    for n in range(2, 18):
        bound *= (2*n-1)*vlo
        assert sum(j**(2*n)*b for j, (_, b) in enumerate(masses)) < bound
    assert 35*vlo > 19**2
    print("Ideal sampler: 10.32333259 < variance = optimal proxy < 10.32333260")


def square_gains():
    # All four parameter sets in Table G.1. Bound exp(-t) and exp(t)
    # by 1-t and 1/(1-t) respectively for 0 <= t < 1.
    t = 2*PI_HI*852/(64*2**24)
    error = F("7.952e-11")
    assert 0 < t < 1 and t + error < 1
    for i in range(7):
        k = 64 - 2**i
        assert (1-t-error)**k > F(".99968")
        assert (1/(1-t)+error)**k < F("1.00032")
    print("Six squares: normalized linear gains between 0.99968 and 1.00032")


def cos_lower():
    # cos is decreasing on [0,pi/2]. Use the degree-10 lower polynomial.
    x = PI_HI/20
    assert 0 < PI_LO/20 < x < 1
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(6))


def upper_tail(x):
    assert x > 0
    return F(exp_minus(x.numerator, x.denominator)[1], S)


def check_threshold(m, small, total, radius, generic):
    c = cos_lower()
    assert 0 < c < 1
    target = F(1, 2**20)
    bound = sum(20*n*upper_tail((radius*c/r)**2/2)
                for n, r in [(small, F('.71')), (total-small, F('.816'))])
    assert bound < target
    assert 4*total*upper_tail(generic**2/2) < target
    # Show that an allowance of 1/4 of 2^-10 for other errors suffices.
    assert radius * F('0.0001275') + F(1, 4096) <= F(1, 1024)
    print(f"m={m}: {total} slots, factor {float(radius):.3f}, "
          f"tail <= {float(bound):.9g} < 2^-20")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to retain all checks.')
    rounded_normal()
    square_gains()
    check_threshold(64, 19751, 20832, F('5.707'), F('7.099'))
    check_threshold(74, 30976, 32412, F('5.741'), F('7.161'))
