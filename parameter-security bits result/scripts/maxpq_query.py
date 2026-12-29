#!/usr/bin/env python3
"""
Query precomputed max-pq tables.

Two functions:
  bits   : given N and PQ (or log2 PQ) -> estimated security bits
  maxpq  : given N and target bits     -> max log2(PQ) (and exact integer PQ)

Table covers target security bits in [80, 140].  Out-of-range queries return
an explicit out_of_range status (no extrapolation).
"""

from __future__ import annotations

import argparse
import csv
import gzip
import math
import sys
from collections import defaultdict
from decimal import Decimal, getcontext
from pathlib import Path

DEFAULT_MODEL = "classical"
DEFAULT_SECRET = "ternary"
DEFAULT_ERROR = "dg_3.19"
MIN_BITS = 80.0
MAX_BITS = 140.0


def log2_big_int(n: int) -> float:
    """Accurate log2 of an arbitrary-size positive integer."""
    if n <= 0:
        raise ValueError("PQ must be positive")
    bl = n.bit_length()
    if bl <= 1000:
        return math.log2(n)
    shift = bl - 60
    top = n >> shift
    return math.log2(top) + shift


def q_from_log2(x: float) -> int:
    """Exact floor(2**x) for large x (no float overflow)."""
    getcontext().prec = 800
    val = Decimal(2) ** Decimal(str(x))
    return int(val)


class Table:
    def __init__(self, path: Path):
        self.rows = []
        if str(path).endswith(".gz"):
            fh = gzip.open(path, "rt", encoding="utf-8")
        else:
            fh = path.open("r", encoding="utf-8")
        with fh as f:
            for r in csv.DictReader(f):
                self.rows.append(
                    {
                        "N": int(r["N"]),
                        "secret": r["secret"],
                        "error": r["error"],
                        "model": r["model"],
                        "target_bits": float(r["target_bits"]),
                        "achieved_bits": float(r["achieved_bits"]),
                        "max_log2_pq": float(r["max_log2_pq"]),
                        "q_max": r.get("q_max", ""),
                    }
                )
        self.by_variant = defaultdict(dict)
        for r in self.rows:
            key = (r["model"], r["secret"], r["error"])
            self.by_variant[key].setdefault(r["N"], {})[r["target_bits"]] = r

    def variants(self):
        return sorted(self.by_variant.keys())

    def ns_for(self, variant):
        return sorted(self.by_variant[variant].keys())

    @staticmethod
    def _interp(x, xs, ys):
        """Piecewise-linear interpolation; xs increasing. Returns None if outside."""
        if x < xs[0] - 1e-9 or x > xs[-1] + 1e-9:
            return None
        if x <= xs[0]:
            return ys[0]
        if x >= xs[-1]:
            return ys[-1]
        for i in range(len(xs) - 1):
            x0, x1 = xs[i], xs[i + 1]
            if x0 <= x <= x1:
                if x1 == x0:
                    return ys[i]
                w = (x - x0) / (x1 - x0)
                return ys[i] * (1 - w) + ys[i + 1] * w
        return None

    def bits_for_exact_n(self, variant, n, x):
        """x = log2(PQ). Returns (status, bits or reason)."""
        rows = self.by_variant.get(variant, {}).get(n)
        if not rows:
            return "missing", f"N={n} not in table for variant {variant}"
        rows = sorted(rows.values(), key=lambda r: r["max_log2_pq"])
        xs = [r["max_log2_pq"] for r in rows]
        ys = [r["achieved_bits"] for r in rows]
        if x > xs[-1] + 1e-9:
            return "out_of_range", f"PQ too large: security below {MIN_BITS:g} bits (outside table)"
        if x < xs[0] - 1e-9:
            return "out_of_range", f"PQ too small: security above {MAX_BITS:g} bits (outside table)"
        return "ok", self._interp(x, xs, ys)

    def maxpq_for_exact_n(self, variant, n, bits):
        if bits < MIN_BITS - 1e-9 or bits > MAX_BITS + 1e-9:
            return "out_of_range", f"target bits {bits:g} outside [{MIN_BITS:g}, {MAX_BITS:g}]"
        rows = self.by_variant.get(variant, {}).get(n)
        if not rows:
            return "missing", f"N={n} not in table for variant {variant}"
        for r in rows.values():
            if abs(r["target_bits"] - bits) < 1e-9:
                return "ok", r
        rows = sorted(rows.values(), key=lambda r: r["target_bits"])
        ts = [r["target_bits"] for r in rows]
        xs = [r["max_log2_pq"] for r in rows]
        x = self._interp(bits, ts, xs)
        if x is None:
            return "out_of_range", f"target bits {bits:g} outside table"
        return "ok", {"max_log2_pq": x, "q_max": "", "achieved_bits": bits, "interpolated": True}

    def _bracket_ns(self, variant, n):
        ns = self.ns_for(variant)
        if not ns:
            return None, None, "no data"
        if n in self.by_variant[variant]:
            return n, n, None
        if n < ns[0] or n > ns[-1]:
            return None, None, f"N={n} outside table range [{ns[0]}, {ns[-1]}]"
        for i in range(len(ns) - 1):
            if ns[i] < n < ns[i + 1]:
                return ns[i], ns[i + 1], None
        return None, None, "no bracket"

    def query_bits(self, n, x, variant):
        n1, n2, err = self._bracket_ns(variant, n)
        if err:
            return "out_of_range", err
        if n1 == n2:
            return self.bits_for_exact_n(variant, n1, x)
        s1, v1 = self.bits_for_exact_n(variant, n1, x)
        s2, v2 = self.bits_for_exact_n(variant, n2, x)
        if s1 != "ok" or s2 != "ok":
            return s1 if s1 != "ok" else s2, v1 if s1 != "ok" else v2
        w = (n - n1) / (n2 - n1)
        return "ok", v1 * (1 - w) + v2 * w

    def query_maxpq(self, n, bits, variant, margin=0.0):
        if bits < MIN_BITS - 1e-9 or bits > MAX_BITS + 1e-9:
            return "out_of_range", f"target bits {bits:g} outside [{MIN_BITS:g}, {MAX_BITS:g}]"
        n1, n2, err = self._bracket_ns(variant, n)
        if err:
            return "out_of_range", err
        # Exact table hit: return stored value directly (no margin).
        if n1 == n2:
            rows = self.by_variant.get(variant, {}).get(n1)
            if rows:
                for r in rows.values():
                    if abs(r["target_bits"] - bits) < 1e-9:
                        return "ok", r
        # Interpolated: add a safety margin on the target bits so the returned
        # PQ is conservative against interpolation error.
        qbits = bits + max(0.0, margin)
        if qbits > MAX_BITS:
            qbits = MAX_BITS
        if n1 == n2:
            return self.maxpq_for_exact_n(variant, n1, qbits)
        s1, v1 = self.maxpq_for_exact_n(variant, n1, qbits)
        s2, v2 = self.maxpq_for_exact_n(variant, n2, qbits)
        if s1 != "ok" or s2 != "ok":
            return s1 if s1 != "ok" else s2, v1 if s1 != "ok" else v2
        w = (n - n1) / (n2 - n1)
        x = v1["max_log2_pq"] * (1 - w) + v2["max_log2_pq"] * w
        return "ok", {"max_log2_pq": x, "q_max": "", "achieved_bits": bits, "interpolated": True}


def main():
    here = Path(__file__).resolve()
    default_data = here.parent.parent / "table" / "maxpq_long.csv.gz"
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", type=Path, default=default_data)
    ap.add_argument("--model", default=DEFAULT_MODEL)
    ap.add_argument("--secret", default=DEFAULT_SECRET)
    ap.add_argument("--error", default=DEFAULT_ERROR)
    ap.add_argument("--m", type=int, default=None, help="root-subset parameter m; N=C(m,k)")
    ap.add_argument("--k", type=int, default=3, help="root-subset parameter k (default 3)")
    sub = ap.add_subparsers(dest="cmd", required=True)

    pb = sub.add_parser("bits")
    pb.add_argument("--N", type=int, default=None)
    g = pb.add_mutually_exclusive_group(required=True)
    g.add_argument("--PQ", type=int)
    g.add_argument("--log2pq", type=float)

    pm = sub.add_parser("maxpq")
    pm.add_argument("--N", type=int, default=None)
    pm.add_argument("--bits", type=float, required=True)
    pm.add_argument("--q", action="store_true", help="also print exact integer PQ")
    pm.add_argument("--margin", type=float, default=0.5,
                    help="safety margin (bits) added for interpolated queries (default 0.5)")

    args = ap.parse_args()
    if args.m is not None:
        if args.k < 1 or args.k > args.m:
            print(f"error: invalid m={args.m}, k={args.k}", file=sys.stderr)
            return 2
        N = math.comb(args.m, args.k)
    elif args.N is not None:
        N = args.N
    else:
        print("error: provide either --m (with optional --k, default 3) or --N", file=sys.stderr)
        return 2

    table = Table(args.data)
    variant = (args.model, args.secret, args.error)
    if variant not in table.by_variant:
        print(f"out_of_range: variant {variant} not in table; available={table.variants()}", file=sys.stderr)
        return 2

    if args.cmd == "bits":
        x = log2_big_int(args.PQ) if args.PQ is not None else float(args.log2pq)
        status, val = table.query_bits(N, x, variant)
        if status != "ok":
            print(f"[{status}] {val}")
            return 1
        print(f"estimated_bits = {val:.4f}  (N={N}, log2(PQ)={x:.4f}, variant={variant})")
    else:
        status, val = table.query_maxpq(N, args.bits, variant, margin=args.margin)
        if status != "ok":
            print(f"[{status}] {val}")
            return 1
        x = val["max_log2_pq"]
        print(f"max_log2_pq = {x:.4f}")
        if args.q:
            q = int(val["q_max"]) if val.get("q_max") else q_from_log2(x)
            print(f"PQ = {q}")
        print(f"(N={N}, target_bits={args.bits:g}, variant={variant})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
