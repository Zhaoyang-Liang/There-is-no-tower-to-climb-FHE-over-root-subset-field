#!/usr/bin/env python3
import json
import os
import time

import maxpq_sweep as m

N = int(os.environ["MPQ_N"])
log2q = float(os.environ["MPQ_LOG2Q"])
secret = os.environ["MPQ_SECRET"]
error = os.environ["MPQ_ERROR"]

for model in ("classical", "quantum"):
    ev = m.Evaluator(N, secret, error, model, cache_path=None)
    k = int(round(log2q * 100))
    t0 = time.time()
    g, per = ev.G(k)
    print(json.dumps({
        "N": N,
        "log2q": log2q,
        "secret": secret,
        "error": error,
        "model": model,
        "min_bits": g,
        "per_attack": per,
        "elapsed_s": round(time.time() - t0, 2),
    }), flush=True)
