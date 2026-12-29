#!/usr/bin/env python3
"""Cross-check sparse-secret fast results against the unmodified lattice estimator."""
import json
import time

from estimator import ND, LWE, RC
from sage.all import ZZ, RealField, log, oo

R = RealField(2048)


def q_from_k(k):
    return ZZ((R(2) ** (R(k) / 100)).floor())


N = 41664
q = q_from_k(141223)
params = LWE.Parameters(
    n=N,
    q=q,
    Xs=ND.SparseTernary(64, 64),
    Xe=ND.DiscreteGaussian(3.19, 0, None),
    m=oo,
)

out = {}
for model, cm in [("classical", RC.MATZOV), ("quantum", RC.ChaLoy21)]:
    out[model] = {}
    for name, fn in [
        ("primal_usvp", lambda cm=cm: LWE.primal_usvp(params, red_cost_model=cm)),
        ("dual_hybrid", lambda cm=cm: LWE.dual_hybrid(params, red_cost_model=cm)),
        ("primal_bdd", lambda cm=cm: LWE.primal_bdd(params, red_cost_model=cm)),
    ]:
        t0 = time.time()
        try:
            r = fn()
            out[model][name] = {
                "bits": float(log(r["rop"], 2).n()),
                "beta": int(r["beta"]),
                "elapsed_s": round(time.time() - t0, 2),
            }
        except Exception as e:
            out[model][name] = {"error": str(e), "elapsed_s": round(time.time() - t0, 2)}
print(json.dumps(out, indent=2))
