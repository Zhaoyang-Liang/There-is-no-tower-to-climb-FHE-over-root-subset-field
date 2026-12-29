#!/usr/bin/env python3
"""Direct (non-interpolated) classical MATZOV estimates for the paper parameter table."""
import csv
import json
import os
import time
from pathlib import Path

import maxpq_sweep as m
from estimator import LWE, RC
from sage.all import log, oo

m.enable_fast_classical()

GROUPS = {
    1: [
        ("I-CKKS-out2", 32768, 768),
        ("I-RS-out1", 41664, 1166),
        ("I-CKKS-out3", 65536, 1166),
    ],
    2: [
        ("II-CKKS-out3", 65536, 1699),
        ("II-RS-out1", 64824, 1699),
    ],
    3: [
        ("III-CKKS-out10", 65536, 1705),
        ("III-RS-out10", 64824, 1722),
    ],
}
SECRETS = ["sparse_ternary_128"]
ERRORS = ["dg_3.2"]

def eval_one(N, log2q, secret, error):
    q = m.q_from_k(int(round(log2q * 100)))
    params = LWE.Parameters(
        n=int(N), q=q, Xs=m.make_secret(secret), Xe=m.make_error(error), m=oo
    )
    cm = RC.MATZOV
    per = {}
    t0 = time.time()
    for name, fn in [
        ("primal_usvp", lambda: LWE.primal_usvp(params, red_cost_model=cm, red_shape_model=m._FAST_GSA)),
        ("dual_hybrid", lambda: LWE.dual_hybrid(params, red_cost_model=cm)),
        ("primal_bdd", lambda: LWE.primal_bdd(params, red_cost_model=cm, red_shape_model=m._FAST_GSA)),
    ]:
        t1 = time.time()
        try:
            r = fn()
            per[name] = {
                "bits": float(log(r["rop"], 2).n()),
                "beta": int(r["beta"]),
                "elapsed_s": round(time.time() - t1, 2),
            }
        except Exception as e:
            per[name] = {"error": str(e), "elapsed_s": round(time.time() - t1, 2)}
    finite = [(k, v["bits"]) for k, v in per.items() if "bits" in v]
    if finite:
        binding, minbits = min(finite, key=lambda kv: kv[1])
    else:
        binding, minbits = "", None
    return {
        "min_bits": minbits,
        "binding_attack": binding,
        "elapsed_s": round(time.time() - t0, 2),
        "per": per,
    }


def main():
    group = int(os.environ.get("MPQ_GROUP", "1"))
    points = GROUPS[group]
    root = Path(__file__).resolve().parent.parent
    out_csv = root / "results" / f"param_table_group{group}_sparse_dg32.csv"
    out_csv.parent.mkdir(parents=True, exist_ok=True)
    rows = []
    for label, N, log2q in points:
        for secret in SECRETS:
            for error in ERRORS:
                res = eval_one(N, log2q, secret, error)
                per = res["per"]
                row = {
                    "group": group,
                    "label": label,
                    "N": N,
                    "log10N": round(__import__("math").log2(N), 4),
                    "log2PQ": log2q,
                    "model": "classical",
                    "secret": secret,
                    "error": error,
                    "primal_usvp_bits": per["primal_usvp"].get("bits", ""),
                    "dual_hybrid_bits": per["dual_hybrid"].get("bits", ""),
                    "primal_bdd_bits": per["primal_bdd"].get("bits", ""),
                    "min_bits": res["min_bits"],
                    "binding_attack": res["binding_attack"],
                    "elapsed_s": res["elapsed_s"],
                }
                rows.append(row)
                print(json.dumps(row), flush=True)
    fields = list(rows[0].keys())
    with out_csv.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)
    print(f"wrote {out_csv}")


if __name__ == "__main__":
    main()
