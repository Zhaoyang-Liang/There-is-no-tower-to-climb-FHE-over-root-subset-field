#!/usr/bin/env python3
"""Verify the four EvalMod parameter sets in Appendix G.3, Table G.1.

The adjacent JSON file contains the public evaluation graphs and scales.
For both signs and every complex t in the specified rectangle, E0 bounds
the error of F relative to exp(sign*i*omega*t) in absolute value. E6 bounds
the error after six squarings. Both include rounding of public coefficients.
Ciphertext arithmetic, key errors and the surrounding transforms are excluded.
"""
import json
from collections import Counter
from fractions import Fraction as Q
from math import comb, isqrt, prod
from pathlib import Path

B = 1 << 320
DEN = 1 << 60
ETA = Q(1, 1 << 24)
ORDER = 360
SQUARES = 6
ZERO = (0, 0)


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Intervals (l, u) denote the closed interval [l/B, u/B].
def ceil_div(n, d):
    return -((-n) // d)


def fixed(n):
    return n * B, n * B


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b, divisor=1):
    ends = [x * y for x in a for y in b]
    return min(ends) // (B * divisor), ceil_div(max(ends), B * divisor)


def divide(a, b):
    require(b[0] > 0, "nonpositive denominator")
    return mul(a, (B * B // b[1], ceil_div(B * B, b[0])))


def round_unique(lo, hi):
    """Prove that every number in a rational interval rounds to one integer."""
    n = (2 * lo.numerator + lo.denominator) // (2 * lo.denominator)
    require(2 * n - 1 < 2 * lo <= 2 * hi < 2 * n + 1, "ambiguous rounding")
    return n


def scales(data, m, levels):
    chain = data["base_chains"][str(m)]
    moduli = list(chain["moduli"])
    require(len(moduli) == 14 and levels in (1, 10), "bad scale schedule")
    if levels == 10:
        params = data["ten_level"]
        require(m == 74 and len(params["extra_primes"]) == 6, "bad ten-level data")
        # fast10/run.py changes M0,...,M12 differently from M13.
        extra = prod(params["extra_primes"])
        moduli = [v * extra for v in moduli[:-1]] + [moduli[-1] * params["r"]**9]
    s = [None] * 14
    s[13] = fixed(chain["terminal_scale"])
    for j in reversed(range(13)):
        # S_j^2 = S_{j+1} M_j / M_{j+1}.
        l, u = s[j + 1]
        low = isqrt(l * moduli[j] * B // moduli[j + 1])
        high_sq = ceil_div(u * moduli[j] * B, moduli[j + 1])
        high = isqrt(high_sq)
        s[j] = low, high + (high * high < high_sq)
    return s


def coefficient(numerator, previous, source):
    """Compile gamma = numerator/DEN at depth h using S_{h-1} and S_j."""
    l, u = previous
    # Compile the magnitude, then restore the sign. No tie is permitted.
    b = round_unique(Q(abs(numerator) * l * l, DEN * B * source[1]),
                     Q(abs(numerator) * u * u, DEN * B * source[0]))
    if numerator < 0:
        b = -b
    # The effective coefficient includes quantization of the public multiplier.
    return divide(mul(fixed(b), source), mul(previous, previous))


# H_j(t) = T_j(t) for even j and sign*i*T_j(t) for odd j.
# A polynomial is a dictionary of interval coefficients in this basis.
def accumulate(out, poly, factor=None):
    for j, value in poly.items():
        term = value if factor is None else mul(factor, value)
        out[j] = add(out.get(j, ZERO), term)


def add_product(out, left, right, sign):
    for j, a in left.items():
        for k, b in right.items():
            v = mul(a, b, 2)
            if (sign < 0) != bool(j & k & 1):
                v = neg(v)
            # The two terms coincide when j or k is zero. Count both.
            for index in (j + k, abs(j - k)):
                out[index] = add(out.get(index, ZERO), v)


def expand(data, graph, s):
    value = {"0": {0: fixed(1)}, "1": {1: fixed(2)}}
    depth = {"1": 0}
    groups, products = [0] * 7, [0] * 7
    forms, uses = set(), Counter()
    post_count = 0
    for kind, name, h, terms, extra in data["graphs"][graph]["ops"]:
        require(name not in value and 1 <= h <= 7 and terms, "invalid graph row")
        out = {}
        if kind == "affine":
            forms.add(name)
            for node, numerator in terms:
                require(node == "0" or depth[node] < h, "illegal form dependency")
                source = fixed(1) if node == "0" else s[depth[node]]
                factor = coefficient(numerator, s[h - 1], source)
                accumulate(out, value[node], factor)
            if extra is not None:
                require(depth[extra] == h, "bad anchor depth")
                accumulate(out, value[extra])
        else:
            require(kind == "dot", "unknown operation")
            groups[h - 1] += 1
            products[h - 1] += len(terms)
            for a, b, sign in terms:
                require(depth[a] == depth[b] == h - 1, "bad product depth")
                require(sign in (-1, 1), "bad product sign")
                uses.update([a, b])
                add_product(out, value[a], value[b], sign)
            if extra == -2:
                # This subtraction takes place at the output scale S_h.
                n = round_unique(Q(2 * s[h][0], B), Q(2 * s[h][1], B))
                accumulate(out, {0: divide(fixed(-n), s[h])})
            elif extra is not None:
                require(extra in forms and depth[extra] == h, "bad post form")
                post_count += 1
                uses[extra] += 1
                accumulate(out, value[extra])
        value[name], depth[name] = out, h

    require(all(uses[node] == 1 for node in forms), "unused or reused form")
    counts = {"fitted24": (24, 4), "shrink7": (22, 10), "sh30": (23, 9)}
    require((len(forms), post_count) == counts[graph], "wrong form count")
    require(groups == [1, 1, 2, 2, 3, 3, 1], "wrong product groups")
    require(products == [1, 1, 2, 2, 4, 5, 3], "wrong product count")
    require(depth["23"] + SQUARES == 13 and sum(products) + SQUARES == 24
            and sum(groups) + SQUARES == 19, "wrong EvalMod cost")
    caps = {"2": 2, "4": 4, "8": 8, "16": 16, "32": 32, "64": 64,
            "5": 6, "9": 14, "17": 30, "20": 24, "21": 48, "22": 56, "23": 120}
    require(all(max(value[k]) <= cap for k, cap in caps.items()), "degree cap exceeded")
    lead = value["23"].get(120, ZERO)
    require(lead[0] > 0 or lead[1] < 0, "cannot certify exact degree 120")
    return value["23"], len(forms), post_count


def atan_sum(d, n):
    return sum(Q((-1)**j, (2 * j + 1) * d**(2 * j + 1)) for j in range(n))


def reference(J):
    # Machin's identity and lower/upper alternating partial sums.
    pi_lo = 16 * atan_sum(5, 86) - 4 * atan_sum(239, 33)
    pi_hi = 16 * atan_sum(5, 85) - 4 * atan_sum(239, 34)
    lo = 2 * pi_lo * (J + 2) * B / 64
    hi = 2 * pi_hi * (J + 2) * B / 64
    omega = lo.numerator // lo.denominator, ceil_div(hi.numerator, hi.denominator)
    result, power = {}, fixed(1)
    for k in range(ORDER + 1):
        # Expand (sign*i*t)^k in the H basis using the binomial theorem.
        for j in range(k % 2, k + 1, 2):
            n = comb(k, (k - j) // 2) * (2 if j else 1)
            term = power[0] * n // (1 << k), ceil_div(power[1] * n, 1 << k)
            result[j] = add(result.get(j, ZERO), neg(term) if k & 2 else term)
        power = mul(power, omega, k + 1)
    return result, Q(omega[1], B), Q(power[1], B)


def upward(q):
    return Q(ceil_div(q.numerator * B, q.denominator), B)


def error_bounds(poly, J):
    target, w, next_coeff = reference(J)
    rho = 1 + 32 * ETA
    a, b = (rho + 1 / rho) / 2, (rho - 1 / rho) / 2
    xmax = (J + Q(1, 8)) / (J + 2) + ETA
    require((xmax / a)**2 + (ETA / b)**2 < 1, "rectangle exceeds ellipse")
    # Thus |H_j| <= rho^j. The Taylor tail starts at order 361.
    ratio = w * rho / (ORDER + 2)
    require(ratio < 1, "unbounded Taylor tail")
    error = next_coeff * rho**(ORDER + 1) / (1 - ratio)
    for j in range(ORDER + 1):
        diff = add(poly.get(j, ZERO), neg(target[j]))
        error += Q(max(map(abs, diff)), B) * rho**j
    e0 = e = upward(error)
    # Bound |exp(sign*i*2^j*omega*t)| by 1/(1 - 2^j*w*ETA).
    for j in range(SQUARES):
        x = (1 << j) * w * ETA
        require(x < 1, "exponential bound unavailable")
        e = upward(e * (2 / (1 - x) + e))
    return e0, e


def ceiling_text(q, digits=14):
    """Print a decimal upper bound with no intermediate floating point."""
    require(0 < q < 1, "unexpected error bound")
    exponent = 0
    while q < 1:
        q *= 10
        exponent -= 1
    n = ceil_div(q.numerator * 10**(digits - 1), q.denominator)
    if n == 10**digits:
        n //= 10
        exponent += 1
    return f"{str(n)[0]}.{str(n)[1:]}e{exponent}"


def main():
    source = Path(__file__).resolve().with_name("evalmod_inputs.json")
    data = json.loads(source.read_text(encoding="utf-8"))
    cases = data["cases"]
    require([row[:5] for row in cases] == [
        ["rs64", 64, 1, 800, "fitted24"], ["rs74", 74, 1, 800, "shrink7"],
        ["j850", 74, 1, 850, "sh30"], ["rs10", 74, 10, 800, "shrink7"]
    ], "unexpected case list")
    for tag, m, levels, J, graph, bound0, bound6 in cases:
        poly, forms, post = expand(data, graph, scales(data, m, levels))
        e0, e6 = error_bounds(poly, J)
        print(f"{tag}  m={m}  levels={levels}  J={J}  {graph}  "
              f"forms={forms} ({post} post)  degree={max(poly)}")
        for label, exact, printed in [("E0", e0, bound0), ("E6", e6, bound6)]:
            require(exact < Q(printed), f"{tag} {label} exceeds the printed bound")
            upper = ceiling_text(exact)
            require(exact <= Q(upper) < Q(printed), "incorrect decimal enclosure")
            print(f"  {label} <= {upper} < {printed}")
    print("Table G.1: all four parameter sets verified. Per input: 24 products, 19 groups, depth 13.")


if __name__ == "__main__":
    main()
