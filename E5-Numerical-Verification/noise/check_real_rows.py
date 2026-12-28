"""Verify the real Schur row bound in Appendix H.5 with SageMath 10.7.

For each root triple, compute two 3-by-3 determinants using complex
interval arithmetic. The check also supplies counts for check_precision.py.
"""
from itertools import combinations
from math import comb
from sage.all import ComplexIntervalField, PolynomialRing, QQ, ZZ


def determinant(matrix, i, j, k):
    """Principal 3-by-3 determinant, with no pivots or interval division."""
    u, v, w = matrix[i], matrix[j], matrix[k]
    return (u[i]*(v[j]*w[k]-v[k]*w[j])
            - u[j]*(v[i]*w[k]-v[k]*w[i])
            + u[k]*(v[i]*w[j]-v[j]*w[i]))


def verify(m, digits, small_rows):
    x = PolynomialRing(ZZ, 'x').gen()
    C = ComplexIntervalField(128)
    f = x**m - x + 2
    roots = f.roots(C, multiplicities=False)
    assert len(roots) == m
    assert all(abs(a) > 1 for a in roots)
    assert all(abs(a-b) > 0 for a, b in combinations(roots, 2))

    def gram(a, b):
        # Sum (ab)^j over 0 <= j < m. Both a and b are roots of f.
        return ((a-2)*(b-2)-1)/(a*b-1)

    symmetric = [[gram(a, b) for b in roots] for a in roots]
    hermitian = [[gram(a, b.conjugate()) for b in roots] for a in roots]
    upper, lower = 0, 0
    count = total = 0
    threshold = QQ(71)/100
    for triple in combinations(range(m), 3):
        s = determinant(symmetric, *triple)
        h = determinant(hermitian, *triple)
        assert 0 in h.imag() and h.real() > 0
        # The Vandermonde factors cancel in this ratio.
        ratio = ((1 + abs(s)/h.real())/2).sqrt()
        upper = max(upper, ratio.upper())
        lower = max(lower, ratio.lower())
        if ratio < threshold:
            count += 1
        else:
            assert ratio > threshold
        total += 1

    assert total == comb(m, 3) and count == small_rows
    assert QQ(digits)/10**6 < lower <= upper < QQ(digits+1)/10**6
    assert upper < QQ(816)/1000
    # For odd k the conjugate rows have the same ratio and no fixed rows.
    assert not count % 2 and not total % 2
    print(f"m={m}: max ratio in (0.{digits}, 0.{digits+1}); "
          f"{count//2}/{total//2} complex slots below 0.71.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to retain all checks.")
    verify(64, 815529, 39502)
    verify(74, 815523, 61952)
