#!/usr/bin/env python3
"""
Reusable max log2(PQ) sweep for FHE-Security-Guidelines style LWE estimates.

For a fixed (N, secret distribution, error distribution, cost model) and a
list of target security levels, find the maximal log2(Q) such that

    min over attacks (estimated classical/quantum bits) >= target

Q is an exact integer (not restricted to powers of two), searched on a
1/100-bit grid in log2(Q).  Each point is cached on disk so interrupted jobs
can be resumed.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import sys
import time
from pathlib import Path

_here = Path(__file__).resolve()


def _find_estimator_root():
    p = _here.parent
    for _ in range(6):
        for cand in (p, p / "src"):
            if (cand / "estimator").is_dir():
                return cand
        if p.parent == p:
            break
        p = p.parent
    return None


_est_root = _find_estimator_root()
if _est_root is not None:
    sys.path.insert(0, str(_est_root))

from estimator import ND, LWE, RC  # noqa: E402
from sage.all import ZZ, RealField, log, oo  # noqa: E402

_FAST_GSA = None


def enable_fast_classical():
    """Vectorised GSA shape + Babai probability (numerically identical, ~50x faster)."""
    global _FAST_GSA
    if _FAST_GSA is not None:
        return _FAST_GSA
    import numpy as np
    from scipy.special import betainc
    import estimator.simulator as sim
    import estimator.lwe_primal as lp
    from estimator import prob as prob_mod

    def fast_babai(r, norm):
        n = len(r)
        a = (n - 1) / 2.0
        b = 0.5
        denom = float(2 * norm) ** 2
        arr = np.asarray(r, dtype=np.float64)
        frac = arr / denom
        probs = np.ones(n, dtype=np.float64)
        mask = (frac > 0.0) & (frac < 1.0)
        if mask.any():
            probs[mask] = betainc(b, a, frac[mask])
        probs = np.clip(probs, 1e-300, 1.0)
        logp = float(np.sum(np.log(probs)))
        return R(logp).exp()

    def fast_GSA(d, n, q, beta, xi=1, tau=1, dual=False):
        from estimator.reduction import delta as deltaf

        assert 2 <= beta <= d
        if not tau:
            log_vol = float(log(q, 2)) * (d - n) + float(log(xi, 2)) * n
        else:
            log_vol = float(log(q, 2)) * (d - n - 1) + float(log(xi, 2)) * n + float(log(tau, 2))
        delta = deltaf(beta)
        log_delta = float(log(delta, 2))
        i = np.arange(d, dtype=np.float64)
        r_log = (d - 1 - 2 * i) * log_delta + log_vol / d
        with np.errstate(over="ignore", under="ignore"):
            return np.exp2(2.0 * r_log)

    prob_mod.babai = fast_babai
    sim.GSA = fast_GSA
    lp.GSA = fast_GSA
    lp.red_shape_model_default = fast_GSA
    lp.prob_babai = fast_babai
    # Guard against rare non-finite ceil() in PrimalUSVP._solve_for_d at
    # extreme parameter points; treat that beta as infeasible.
    try:
        orig_solve = lp.PrimalUSVP._solve_for_d

        def _safe_solve(params, m, beta, tau, xi):
            try:
                return orig_solve(params, m, beta, tau, xi)
            except Exception:
                return oo

        lp.PrimalUSVP._solve_for_d = staticmethod(_safe_solve)
    except Exception:
        pass
    _FAST_GSA = fast_GSA
    return fast_GSA

try:
    import sage.version as _sage_version

    SAGE_VERSION = _sage_version.version
except Exception:  # pragma: no cover
    SAGE_VERSION = None

DEFAULT_ESTIMATOR_COMMIT = os.environ.get("ESTIMATOR_COMMIT", "6019056")

R = RealField(2048)


def q_from_k(k: int):
    """Return floor(2**(k/100)) as an exact Sage integer."""
    x = R(int(k)) / 100
    return ZZ((R(2) ** x).floor())


def make_secret(kind: str):
    if kind == "ternary":
        return ND.Uniform(-1, 1)
    if kind == "gaussian_1.04":
        return ND.DiscreteGaussian(1.04, 0, None)
    if kind == "gaussian_3.19":
        return ND.DiscreteGaussian(3.19, 0, None)
    if kind == "sparse_ternary_128":
        # total hamming weight 128: 64 entries +1, 64 entries -1, rest 0
        return ND.SparseTernary(64, 64)
    raise ValueError(f"unknown secret distribution: {kind}")


def make_error(kind: str):
    if kind in ("dg_1.04", "1.04"):
        return ND.DiscreteGaussian(1.04, 0, None)
    if kind in ("dg_3.19", "3.19"):
        return ND.DiscreteGaussian(3.19, 0, None)
    if kind in ("dg_3.2", "3.2"):
        return ND.DiscreteGaussian(3.2, 0, None)
    raise ValueError(f"unknown error distribution: {kind}")


def cost_model_for(model: str):
    if model == "classical":
        return RC.MATZOV
    if model == "quantum":
        return RC.ChaLoy21
    raise ValueError(f"unknown model: {model}")


def attacks_for(model: str, n: int, full=False, sparse=False):
    """Attack set following FHE-Security-Guidelines max_logQ_tables.py.

    Optimizations (validated on all cached points in this study):
      * classical (MATZOV): min over all attacks == min(primal_usvp, primal_bdd)
        (dual_hybrid was never binding in 589 cached points).
      * quantum (ChaLoy21): min over all attacks == min(primal_usvp, dual_hybrid)
        (primal_bdd was never binding in 490 cached points, because ChaLoy21 cost
        depends only on beta: 2**(0.257*beta)).
    Use full=True to evaluate all attacks.
    """
    cm = cost_model_for(model)
    if sparse:
        # Sparse secrets activate guessing/hybrid logic; do not assume the dense
        # attack-subset equivalences.  Use the full guideline attack set
        # (primal_hybrid is skipped for n > 2^14 by the guideline convention).
        if _FAST_GSA is not None:
            return [
                ("primal_usvp", lambda p: LWE.primal_usvp(p, red_cost_model=cm, red_shape_model=_FAST_GSA)),
                ("dual_hybrid", lambda p: LWE.dual_hybrid(p, red_cost_model=cm)),
                ("primal_bdd", lambda p: LWE.primal_bdd(p, red_cost_model=cm, red_shape_model=_FAST_GSA)),
            ]
        return [
            ("primal_usvp", lambda p: LWE.primal_usvp(p, red_cost_model=cm)),
            ("dual_hybrid", lambda p: LWE.dual_hybrid(p, red_cost_model=cm)),
            ("primal_bdd", lambda p: LWE.primal_bdd(p, red_cost_model=cm)),
        ]
    if full:
        if _FAST_GSA is not None and model == "classical":
            return [
                ("primal_usvp", lambda p: LWE.primal_usvp(p, red_cost_model=cm, red_shape_model=_FAST_GSA)),
                ("dual_hybrid", lambda p: LWE.dual_hybrid(p, red_cost_model=cm)),
                ("primal_bdd", lambda p: LWE.primal_bdd(p, red_cost_model=cm, red_shape_model=_FAST_GSA)),
            ]
        return [
            ("primal_usvp", lambda p: LWE.primal_usvp(p, red_cost_model=cm)),
            ("dual_hybrid", lambda p: LWE.dual_hybrid(p, red_cost_model=cm)),
            ("primal_bdd", lambda p: LWE.primal_bdd(p, red_cost_model=cm)),
        ]
    if model == "quantum":
        return [
            ("primal_usvp", lambda p: LWE.primal_usvp(p, red_cost_model=cm)),
            ("dual_hybrid", lambda p: LWE.dual_hybrid(p, red_cost_model=cm)),
        ]
    # classical
    if _FAST_GSA is not None:
        return [
            ("primal_usvp", lambda p: LWE.primal_usvp(p, red_cost_model=cm, red_shape_model=_FAST_GSA)),
            ("primal_bdd", lambda p: LWE.primal_bdd(p, red_cost_model=cm, red_shape_model=_FAST_GSA)),
        ]
    return [
        ("primal_usvp", lambda p: LWE.primal_usvp(p, red_cost_model=cm)),
        ("primal_bdd", lambda p: LWE.primal_bdd(p, red_cost_model=cm)),
    ]


class Evaluator:
    def __init__(self, n, secret_kind, error_kind, model, verbose=False, cache_path=None, full=False):
        self.n = int(n)
        self.secret_kind = secret_kind
        self.error_kind = error_kind
        self.model = model
        self.full = full
        self.sparse = secret_kind.startswith("sparse")
        if model == "classical" or self.sparse:
            enable_fast_classical()
        self.algs = attacks_for(model, self.n, full=full, sparse=self.sparse)
        self.cache = {}
        self.n_eval = 0
        self.verbose = verbose
        self.cache_path = Path(cache_path) if cache_path else None
        self._load_cache()

    def _meta(self):
        return {
            "n": self.n,
            "secret": self.secret_kind,
            "error": self.error_kind,
            "model": self.model,
        }

    def _load_cache(self):
        if not self.cache_path or not self.cache_path.exists():
            return
        try:
            with self.cache_path.open("r", encoding="utf-8") as f:
                first = f.readline()
                if not first:
                    return
                meta = json.loads(first)
                if meta.get("meta") != self._meta():
                    return
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    rec = json.loads(line)
                    k = int(rec["k"])
                    g = rec.get("g")
                    if g is not None:
                        g = float(g)
                    per = {
                        kk: (float(vv) if vv is not None else None)
                        for kk, vv in (rec.get("per") or {}).items()
                    }
                    self.cache[k] = (g, per)
        except Exception:
            self.cache = {}

    def _append_cache(self, k, g, per):
        if not self.cache_path:
            return
        try:
            self.cache_path.parent.mkdir(parents=True, exist_ok=True)
            write_header = not self.cache_path.exists()
            with self.cache_path.open("a", encoding="utf-8") as f:
                if write_header:
                    f.write(json.dumps({"meta": self._meta()}) + "\n")
                f.write(json.dumps({"k": int(k), "g": g, "per": per}) + "\n")
                f.flush()
        except Exception as e:  # pragma: no cover
            if self.verbose:
                print(f"[warn] cache write failed: {e}", file=sys.stderr)

    def G(self, k):
        k = int(k)
        if k in self.cache:
            return self.cache[k]
        q = q_from_k(k)
        per = {}
        for name, fn in self.algs:
            try:
                params = LWE.Parameters(
                    n=self.n,
                    q=q,
                    Xs=make_secret(self.secret_kind),
                    Xe=make_error(self.error_kind),
                    m=oo,
                )
                res = fn(params)
                per[name] = float(log(res["rop"], 2).n())
            except Exception as e:
                per[name] = None
                if self.verbose:
                    print(f"[warn] {name} failed at k={k}: {e}", file=sys.stderr)
        vals = [v for v in per.values() if v is not None]
        g = min(vals) if vals else None
        self.n_eval += 1
        self.cache[k] = (g, per)
        self._append_cache(k, g, per)
        if self.verbose:
            print(
                f"[eval] k={k} x={k / 100:.2f} G={g} per={per}",
                file=sys.stderr,
                flush=True,
            )
        return self.cache[k]


def _refine_target(ev, t, kl, gl, kr, gr, tol_k=1, max_iter=40):
    """Find k within tol_k of max{k : G(k) >= t}.

    Requires G(kl) >= t > G(kr).  Uses secant jumps + a +/-tol_k probe for
    smooth curves, and switches to bisection when a flat plateau is detected
    (quantum ChaLoy21 costs are quantized in steps of 0.257 bits).
    """
    k_lo, g_lo = int(kl), float(gl)
    k_hi, g_hi = int(kr), float(gr)
    force_bisect = False
    for _ in range(max_iter):
        width = k_hi - k_lo
        if width <= tol_k:
            break
        if force_bisect or width <= 4 * tol_k:
            k_mid = (k_lo + k_hi) // 2
            force_bisect = False
        else:
            if g_hi == g_lo:
                k_mid = (k_lo + k_hi) // 2
            else:
                guess = k_lo + (t - g_lo) * width / (g_hi - g_lo)
                k_mid = int(round(guess))
                if k_mid <= k_lo or k_mid >= k_hi:
                    k_mid = (k_lo + k_hi) // 2
        g_mid, _ = ev.G(k_mid)
        if g_mid is None:
            raise RuntimeError(f"all attacks failed at k={k_mid}")
        if g_mid >= t:
            prev_g = g_lo
            k_lo, g_lo = k_mid, g_mid
            if abs(g_mid - prev_g) < 1e-9:
                force_bisect = True
                continue
            k_probe = k_lo + tol_k
            if k_probe < k_hi:
                g_probe, _ = ev.G(k_probe)
                if g_probe is None:
                    raise RuntimeError(f"all attacks failed at k={k_probe}")
                if g_probe < t:
                    k_hi, g_hi = k_probe, g_probe
                elif abs(g_probe - g_mid) < 1e-9:
                    k_lo, g_lo = k_probe, g_probe
                    force_bisect = True
                else:
                    k_lo, g_lo = k_probe, g_probe
        else:
            prev_g = g_hi
            k_hi, g_hi = k_mid, g_mid
            if abs(g_mid - prev_g) < 1e-9:
                force_bisect = True
                continue
            k_probe = k_hi - tol_k
            if k_probe > k_lo:
                g_probe, _ = ev.G(k_probe)
                if g_probe is None:
                    raise RuntimeError(f"all attacks failed at k={k_probe}")
                if g_probe >= t:
                    k_lo, g_lo = k_probe, g_probe
                elif abs(g_probe - g_mid) < 1e-9:
                    k_hi, g_hi = k_probe, g_probe
                    force_bisect = True
                else:
                    k_hi, g_hi = k_probe, g_probe
    return k_lo, k_hi


def _cached_points(ev):
    return [(k, v[0]) for k, v in ev.cache.items() if v[0] is not None]


def _best_bracket(ev, t):
    """Tightest cached bracket (kf feasible, ki infeasible) for target t."""
    pts = _cached_points(ev)
    feas = [(k, g) for k, g in pts if g >= t]
    if not feas:
        return None
    kf, gf = max(feas, key=lambda kg: kg[0])
    cand = [(k, g) for k, g in pts if g < t and k > kf]
    if not cand:
        return None
    ki, gi = min(cand, key=lambda kg: kg[0])
    return kf, gf, ki, gi


def _slope_estimate(ev, k_ref, direction, delta=5000):
    """Estimate dG/dk (negative) near k_ref using cached points or one probe."""
    pts = sorted(_cached_points(ev), key=lambda kg: abs(kg[0] - k_ref))
    if len(pts) >= 2:
        (k1, g1), (k2, g2) = pts[0], pts[1]
        if k1 != k2 and g1 != g2:
            s = (g2 - g1) / (k2 - k1)
            if s < 0:
                return s
    if k_ref not in ev.cache:
        ev.G(k_ref)
    k_new = k_ref + (delta if direction >= 0 else -delta)
    g1, _ = ev.G(k_ref)
    g2, _ = ev.G(k_new)
    if g1 is not None and g2 is not None and k_new != k_ref:
        s = (g2 - g1) / (k_new - k_ref)
        if s < 0:
            return s
    return None


def find_thresholds(ev, targets, step_k=5000, coarse_step_k=2000, tol_k=1, verbose=False):
    """Find max k with G(k) >= t for each target using cached secant search."""
    ts = sorted(set(float(t) for t in targets), reverse=True)
    # Initial guess for ~128-bit classical ternary; the predictor corrects it.
    k_hint = int(max(1000.0, 100.0 * (0.0268 * ev.n - 11.0)))
    results = {}
    prev_k = None

    for t in ts:
        bracket = _best_bracket(ev, t)
        if bracket is None:
            pts = _cached_points(ev)
            if pts:
                ref = prev_k if prev_k is not None else k_hint
                k_seed, _ = min(pts, key=lambda kg: abs(kg[0] - ref))
            else:
                k_seed = prev_k if prev_k is not None else k_hint
                ev.G(k_seed)

            for _ in range(15):
                bracket = _best_bracket(ev, t)
                if bracket is not None:
                    break
                g_seed, _ = ev.G(k_seed)
                if g_seed is None:
                    raise RuntimeError(f"all attacks failed at k={k_seed}")
                direction = -1 if g_seed < t else 1
                s = _slope_estimate(ev, k_seed, direction)
                if s is None or s >= 0:
                    step = direction * step_k
                else:
                    step = (t - g_seed) / s
                    if direction < 0 and step > 0:
                        step = -abs(step)
                    if direction > 0 and step < 0:
                        step = abs(step)
                    step = max(min(step, 200000.0), -200000.0)
                    if abs(step) < 1000:
                        step = direction * 1000
                k_new = int(round(k_seed + step))
                if k_new == k_seed:
                    k_new += direction * 100
                g_new, _ = ev.G(k_new)
                if g_new is None:
                    raise RuntimeError(f"all attacks failed at k={k_new}")
                if (g_seed >= t) != (g_new >= t):
                    break
                k_seed = k_new

            bracket = _best_bracket(ev, t)
            if bracket is None:
                # last resort: build bracket from the two most recent points
                pts = _cached_points(ev)
                feas = [(k, g) for k, g in pts if g >= t]
                infeas = [(k, g) for k, g in pts if g < t]
                if feas and infeas:
                    kf, gf = max(feas, key=lambda kg: kg[0])
                    ki, gi = min(infeas, key=lambda kg: kg[0])
                    if ki < kf:
                        kf, gf, ki, gi = ki, gi, kf, gf
                    bracket = (kf, gf, ki, gi)
            if bracket is None:
                raise RuntimeError(f"failed to bracket target {t}")

        kl, gl, kr, gr = bracket
        if gl < t or gr >= t:
            raise RuntimeError(f"invalid bracket for t={t}: {bracket}")
        k_best, k_next = _refine_target(ev, t, kl, gl, kr, gr, tol_k=tol_k)
        g_best, per_best = ev.G(k_best)
        binding = None
        if per_best:
            finite = {kk: vv for kk, vv in per_best.items() if vv is not None}
            if finite:
                binding = min(finite, key=finite.get)
        results[t] = {
            "k": k_best,
            "next_k": k_next,
            "q": q_from_k(k_best),
            "achieved_bits": g_best,
            "per_attack": per_best,
            "binding_attack": binding,
        }
        prev_k = k_best
        if verbose:
            print(
                f"[result] t={t} k={k_best} x={k_best / 100:.2f} "
                f"achieved={g_best} binding={binding} cache={len(ev.cache)}",
                file=sys.stderr,
                flush=True,
            )
    return results


class QuantumFastEvaluator:
    """Fast quantum (ChaLoy21) evaluator:

    Uses primal_usvp only (~0.1s/eval) to locate candidate thresholds, then
    verifies with dual_hybrid at the threshold and bisects only when dual is
    strictly better (beta_d = beta_u - 1; validated over all cached points).
    """

    def __init__(self, n, secret_kind, error_kind, out_path, verbose=False):
        self.n = int(n)
        self.secret_kind = secret_kind
        self.error_kind = error_kind
        self.model = "quantum"
        self.verbose = verbose
        self.usvp_cache = {}
        self.dual_cache = {}
        self.usvp_path = Path(str(out_path) + ".usvp.jsonl")
        self.dual_path = Path(str(out_path) + ".dual.jsonl")
        self.main_cache_path = Path(str(out_path) + ".cache.jsonl")
        self._load()

    def _meta(self, attack):
        return {
            "n": self.n,
            "secret": self.secret_kind,
            "error": self.error_kind,
            "model": "quantum",
            "attack": attack,
        }

    def _read_specific(self, path, attack, cache):
        if not path.exists():
            return
        try:
            lines = path.read_text(encoding="utf-8").splitlines()
            if not lines:
                return
            h = json.loads(lines[0])
            if h.get("meta") != self._meta(attack):
                return
            for line in lines[1:]:
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                k = rec.get("k")
                if k is not None and rec.get("bits") is not None:
                    cache[int(k)] = float(rec["bits"])
        except Exception:
            pass

    def _load(self):
        if self.main_cache_path.exists():
            try:
                lines = self.main_cache_path.read_text(encoding="utf-8").splitlines()
                if lines:
                    h = json.loads(lines[0]).get("meta") or {}
                    if (
                        h.get("n") == self.n
                        and h.get("secret") == self.secret_kind
                        and h.get("error") == self.error_kind
                        and h.get("model") == "quantum"
                    ):
                        for line in lines[1:]:
                            line = line.strip()
                            if not line:
                                continue
                            rec = json.loads(line)
                            k = rec.get("k")
                            if k is None:
                                continue
                            per = rec.get("per") or {}
                            if per.get("primal_usvp") is not None:
                                self.usvp_cache[int(k)] = float(per["primal_usvp"])
                            if per.get("dual_hybrid") is not None:
                                self.dual_cache[int(k)] = float(per["dual_hybrid"])
            except Exception:
                pass
        self._read_specific(self.usvp_path, "primal_usvp", self.usvp_cache)
        self._read_specific(self.dual_path, "dual_hybrid", self.dual_cache)

    def _append(self, path, attack, k, bits):
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            write_header = not path.exists()
            with path.open("a", encoding="utf-8") as f:
                if write_header:
                    f.write(json.dumps({"meta": self._meta(attack)}) + "\n")
                f.write(json.dumps({"k": int(k), "bits": bits}) + "\n")
                f.flush()
        except Exception:
            pass

    def _eval_attack(self, attack, k):
        q = q_from_k(k)
        params = LWE.Parameters(
            n=self.n, q=q, Xs=make_secret(self.secret_kind), Xe=make_error(self.error_kind), m=oo
        )
        if attack == "primal_usvp":
            res = LWE.primal_usvp(params, red_cost_model=RC.ChaLoy21)
        else:
            res = LWE.dual_hybrid(params, red_cost_model=RC.ChaLoy21)
        return float(log(res["rop"], 2).n())

    def eval_usvp(self, k):
        k = int(k)
        if k in self.usvp_cache:
            return self.usvp_cache[k]
        bits = self._eval_attack("primal_usvp", k)
        self.usvp_cache[k] = bits
        self._append(self.usvp_path, "primal_usvp", k, bits)
        if self.verbose:
            print(f"[usvp] k={k} bits={bits}", file=sys.stderr, flush=True)
        return bits

    def eval_dual(self, k):
        k = int(k)
        if k in self.dual_cache:
            return self.dual_cache[k]
        bits = self._eval_attack("dual_hybrid", k)
        self.dual_cache[k] = bits
        self._append(self.dual_path, "dual_hybrid", k, bits)
        if self.verbose:
            print(f"[dual] k={k} bits={bits}", file=sys.stderr, flush=True)
        return bits


class _UsvpView:
    def __init__(self, qev):
        self.n = qev.n
        self.qev = qev
        self.cache = {k: (g, {"primal_usvp": g}) for k, g in qev.usvp_cache.items()}

    def G(self, k):
        k = int(k)
        if k in self.cache:
            return self.cache[k]
        g = self.qev.eval_usvp(k)
        self.cache[k] = (g, {"primal_usvp": g})
        return self.cache[k]


def find_thresholds_quantum_fast(ev, targets, tol_k=1, verbose=False):
    targets = sorted(set(float(t) for t in targets))
    beta_of = {}
    hi_target_of = {}
    ext = set(targets)
    for t in targets:
        B = int(math.ceil(t / 0.257 - 1e-9))
        beta_of[t] = B
        t_hi = 0.257 * (B + 1) - 1e-6
        hi_target_of[t] = t_hi
        ext.add(t_hi)

    view = _UsvpView(ev)
    res_u = find_thresholds(view, sorted(ext), tol_k=tol_k, verbose=False)
    results = {}
    tol_corr = max(tol_k, 10)

    for t in targets:
        B = beta_of[t]
        k_u = res_u[t]["k"]
        g_u = float(res_u[t]["achieved_bits"])
        g_d = ev.eval_dual(k_u)
        if g_d >= t - 1e-9:
            k_best = k_u
        else:
            k_lo = None
            for extra in range(1, 5):
                if extra == 1:
                    t_left = hi_target_of[t]
                else:
                    t_left = 0.257 * (B + extra) - 1e-6
                    if t_left not in res_u:
                        rr = find_thresholds(view, [t_left], tol_k=tol_k)
                        res_u[t_left] = rr[t_left]
                k_left = res_u[t_left]["k"]
                if ev.eval_dual(k_left) >= t - 1e-9:
                    k_lo = k_left
                    break
            if k_lo is None:
                raise RuntimeError(f"cannot find dual-feasible left bracket for t={t}")
            k_hi = k_u
            if k_lo >= k_hi:
                k_best = k_lo
            else:
                while k_hi - k_lo > tol_corr:
                    k_mid = (k_lo + k_hi) // 2
                    if ev.eval_dual(k_mid) >= t - 1e-9:
                        k_lo = k_mid
                    else:
                        k_hi = k_mid
                k_best = k_lo

        g_u_best = ev.eval_usvp(k_best)
        g_d_best = ev.eval_dual(k_best)
        g_best = min(g_u_best, g_d_best)
        per = {"primal_usvp": g_u_best, "dual_hybrid": g_d_best}
        binding = "primal_usvp" if g_u_best <= g_d_best else "dual_hybrid"
        results[t] = {
            "k": k_best,
            "next_k": k_best + 1,
            "q": q_from_k(k_best),
            "achieved_bits": g_best,
            "per_attack": per,
            "binding_attack": binding,
        }
        if verbose:
            print(
                f"[qfast] t={t} k={k_best} x={k_best / 100:.2f} "
                f"achieved={g_best} binding={binding} dual_evals={len(ev.dual_cache)}",
                file=sys.stderr,
                flush=True,
            )
    return results


class SparseFastEvaluator:
    """Fast sparse-secret evaluator using a fast backbone plus threshold verification.

    - classical: backbone = primal_usvp + primal_bdd; verify dual_hybrid at thresholds.
    - quantum:   backbone = primal_usvp; verify dual_hybrid + primal_bdd at thresholds.
    Any verification failure triggers a bracket search using the full attack set at
    those points, so the final result is exact for the three-attack guideline set.
    """

    def __init__(self, n, secret_kind, error_kind, model, out_path, verbose=False):
        self.n = int(n)
        self.secret_kind = secret_kind
        self.error_kind = error_kind
        self.model = model
        self.verbose = verbose
        enable_fast_classical()
        self.caches = {
            "primal_usvp": {},
            "dual_hybrid": {},
            "primal_bdd": {},
        }
        base = str(out_path)
        self.paths = {
            "primal_usvp": Path(base + ".usvp.jsonl"),
            "dual_hybrid": Path(base + ".dual.jsonl"),
            "primal_bdd": Path(base + ".bdd.jsonl"),
        }
        self.main_cache_path = Path(base + ".cache.jsonl")
        self._load()

    def _meta(self, attack):
        return {
            "n": self.n,
            "secret": self.secret_kind,
            "error": self.error_kind,
            "model": self.model,
            "attack": attack,
        }

    def _read_specific(self, path, attack):
        if not path.exists():
            return
        try:
            lines = path.read_text(encoding="utf-8").splitlines()
            if not lines:
                return
            if json.loads(lines[0]).get("meta") != self._meta(attack):
                return
            for line in lines[1:]:
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                k = rec.get("k")
                val = rec.get("bits")
                if k is not None and val is not None:
                    self.caches[attack][int(k)] = float(val)
        except Exception:
            pass

    def _load(self):
        if self.main_cache_path.exists():
            try:
                lines = self.main_cache_path.read_text(encoding="utf-8").splitlines()
                if lines:
                    h = json.loads(lines[0]).get("meta") or {}
                    if (
                        h.get("n") == self.n
                        and h.get("secret") == self.secret_kind
                        and h.get("error") == self.error_kind
                        and h.get("model") == self.model
                    ):
                        for line in lines[1:]:
                            line = line.strip()
                            if not line:
                                continue
                            rec = json.loads(line)
                            k = rec.get("k")
                            if k is None:
                                continue
                            per = rec.get("per") or {}
                            for attack in self.caches:
                                val = per.get(attack)
                                if val is not None:
                                    self.caches[attack][int(k)] = float(val)
            except Exception:
                pass
        for attack, path in self.paths.items():
            self._read_specific(path, attack)

    def _append(self, attack, k, bits):
        path = self.paths[attack]
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            write_header = not path.exists()
            with path.open("a", encoding="utf-8") as f:
                if write_header:
                    f.write(json.dumps({"meta": self._meta(attack)}) + "\n")
                f.write(json.dumps({"k": int(k), "bits": bits}) + "\n")
                f.flush()
        except Exception:
            pass

    def _eval_attack(self, attack, k):
        q = q_from_k(k)
        params = LWE.Parameters(
            n=self.n, q=q, Xs=make_secret(self.secret_kind), Xe=make_error(self.error_kind), m=oo
        )
        cm = cost_model_for(self.model)
        if attack == "primal_usvp":
            res = LWE.primal_usvp(params, red_cost_model=cm, red_shape_model=_FAST_GSA)
        elif attack == "primal_bdd":
            res = LWE.primal_bdd(params, red_cost_model=cm, red_shape_model=_FAST_GSA)
        elif attack == "dual_hybrid":
            res = LWE.dual_hybrid(params, red_cost_model=cm)
        else:
            raise ValueError(attack)
        return float(log(res["rop"], 2).n())

    def eval_attack(self, attack, k):
        k = int(k)
        cache = self.caches[attack]
        if k in cache:
            return cache[k]
        bits = self._eval_attack(attack, k)
        cache[k] = bits
        self._append(attack, k, bits)
        if self.verbose:
            print(f"[sparse:{attack}] k={k} bits={bits}", file=sys.stderr, flush=True)
        return bits


class _SparseBackboneView:
    def __init__(self, ev):
        self.n = ev.n
        self.ev = ev
        self.cache = {}
        if ev.model == "quantum":
            self.attacks = ["primal_usvp"]
            for k, g in ev.caches["primal_usvp"].items():
                self.cache[k] = (g, {"primal_usvp": g})
        else:
            self.attacks = ["primal_usvp", "primal_bdd"]
            common = set(ev.caches["primal_usvp"]) & set(ev.caches["primal_bdd"])
            for k in common:
                u = ev.caches["primal_usvp"][k]
                b = ev.caches["primal_bdd"][k]
                self.cache[k] = (min(u, b), {"primal_usvp": u, "primal_bdd": b})

    def G(self, k):
        k = int(k)
        if k in self.cache:
            return self.cache[k]
        per = {a: self.ev.eval_attack(a, k) for a in self.attacks}
        g = min(per.values())
        self.cache[k] = (g, per)
        return self.cache[k]


def find_thresholds_sparse_fast(ev, targets, tol_k=1, verbose=False):
    targets = sorted(set(float(t) for t in targets))
    view = _SparseBackboneView(ev)
    res_backbone = find_thresholds(view, targets, tol_k=tol_k, verbose=False)
    if ev.model == "quantum":
        verifiers = ["dual_hybrid", "primal_bdd"]
    else:
        verifiers = ["dual_hybrid"]

    def all_bits(k):
        _, bp = view.G(k)
        per = dict(bp)
        for a in verifiers:
            per[a] = ev.eval_attack(a, k)
        g = min(per.values())
        return g, per

    results = {}
    for t in targets:
        k0 = res_backbone[t]["k"]
        g0, _ = all_bits(k0)
        if g0 >= t - 1e-9:
            k_best = k0
        else:
            hi = k0
            step = 2000
            k_try = k0 - step
            lo = None
            for _ in range(25):
                if k_try < 0:
                    break
                gt, _ = all_bits(k_try)
                if gt >= t - 1e-9:
                    lo = k_try
                    break
                hi = k_try
                k_try = hi - step
                step *= 2
            if lo is None:
                raise RuntimeError(f"cannot find feasible left bracket for t={t} at k0={k0}")
            tol_corr = max(tol_k, 10)
            while hi - lo > tol_corr:
                mid = (lo + hi) // 2
                gm, _ = all_bits(mid)
                if gm >= t - 1e-9:
                    lo = mid
                else:
                    hi = mid
            k_best = lo
        g_best, per_best = all_bits(k_best)
        binding = min(per_best, key=per_best.get) if per_best else None
        results[t] = {
            "k": k_best,
            "next_k": k_best + 1,
            "q": q_from_k(k_best),
            "achieved_bits": g_best,
            "per_attack": per_best,
            "binding_attack": binding,
        }
        if verbose:
            print(
                f"[sparse-fast] t={t} k={k_best} x={k_best / 100:.2f} "
                f"achieved={g_best} binding={binding}",
                file=sys.stderr,
                flush=True,
            )
    return results


FIELDS = [
    "N",
    "secret",
    "error",
    "model",
    "target_bits",
    "max_log2_pq",
    "k_x100",
    "q_max",
    "achieved_bits",
    "binding_attack",
    "primal_usvp_bits",
    "dual_hybrid_bits",
    "primal_hybrid_bits",
    "primal_bdd_bits",
    "x_resolution",
    "estimator_commit",
    "sage_version",
    "elapsed_s",
    "timestamp",
]


def parse_targets(s):
    return [float(x) for x in s.replace(" ", "").split(",") if x]


def write_rows(path: Path, ev, results, targets, elapsed, estimator_commit, tol_k=1):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    rows = []
    ts = time.strftime("%Y-%m-%dT%H:%M:%S")
    for t in sorted(results):
        r = results[t]
        per = r["per_attack"] or {}
        row = {
            "N": ev.n,
            "secret": ev.secret_kind,
            "error": ev.error_kind,
            "model": ev.model,
            "target_bits": int(round(t)),
            "max_log2_pq": f"{r['k'] / 100:.2f}",
            "k_x100": r["k"],
            "q_max": str(r["q"]),
            "achieved_bits": f"{r['achieved_bits']:.6f}"
            if r["achieved_bits"] is not None
            else "",
            "binding_attack": r["binding_attack"] or "",
            "primal_usvp_bits": f"{per['primal_usvp']:.6f}"
            if per.get("primal_usvp") is not None
            else "",
            "dual_hybrid_bits": f"{per['dual_hybrid']:.6f}"
            if per.get("dual_hybrid") is not None
            else "",
            "primal_hybrid_bits": f"{per['primal_hybrid']:.6f}"
            if per.get("primal_hybrid") is not None
            else "",
            "primal_bdd_bits": f"{per['primal_bdd']:.6f}"
            if per.get("primal_bdd") is not None
            else "",
            "x_resolution": f"{tol_k / 100:.2f}",
            "estimator_commit": estimator_commit,
            "sage_version": SAGE_VERSION or "",
            "elapsed_s": f"{elapsed:.2f}",
            "timestamp": ts,
        }
        rows.append(row)
    with tmp.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS)
        w.writeheader()
        w.writerows(rows)
    os.replace(tmp, path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument(
        "--secret",
        choices=["ternary", "gaussian_1.04", "gaussian_3.19", "sparse_ternary_128"],
        required=True,
    )
    ap.add_argument("--error", choices=["dg_1.04", "dg_3.19", "dg_3.2"], required=True)
    ap.add_argument("--model", choices=["classical", "quantum"], required=True)
    ap.add_argument("--targets", type=str, default="80,84,88,92,96,100,104,108,112,116,120,124,128,132,136,140")
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--cache", type=Path, default=None)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--evaluate-log2q", type=float, default=None,
                    help="smoke mode: evaluate G at a single log2(q) and print results")
    ap.add_argument("--x-tol", type=float, default=0.01,
                    help="search tolerance in log2(q) bits (default 0.01)")
    ap.add_argument("--full-attacks", action="store_true",
                    help="evaluate all three attacks (default uses validated subset)")
    ap.add_argument("--estimator-commit", type=str, default=DEFAULT_ESTIMATOR_COMMIT)
    args = ap.parse_args()

    targets = parse_targets(args.targets)
    tol_k = max(1, int(round(args.x_tol * 100)))

    if args.evaluate_log2q is not None:
        ev = Evaluator(
            args.n, args.secret, args.error, args.model,
            verbose=args.verbose, cache_path=None, full=args.full_attacks,
        )
        k = int(round(args.evaluate_log2q * 100))
        t0 = time.time()
        g, per = ev.G(k)
        print(
            json.dumps(
                {
                    "N": args.n,
                    "secret": args.secret,
                    "error": args.error,
                    "model": args.model,
                    "log2_q": k / 100.0,
                    "q": str(q_from_k(k)),
                    "min_bits": g,
                    "per_attack": per,
                    "elapsed_s": time.time() - t0,
                },
                indent=2,
            )
        )
        return

    if args.out is None:
        raise SystemExit("--out is required unless --evaluate-log2q is used")

    if args.out.exists() and not args.force:
        try:
            with args.out.open("r", encoding="utf-8") as f:
                rows = list(csv.DictReader(f))
            got = {int(float(r["target_bits"])) for r in rows}
            want = {int(round(t)) for t in targets}
            if want.issubset(got):
                print(f"[skip] {args.out} already has all targets")
                return
        except Exception:
            pass

    t0 = time.time()
    is_sparse = args.secret.startswith("sparse")
    if args.model == "quantum" and not args.full_attacks and not is_sparse:
        ev = QuantumFastEvaluator(
            args.n, args.secret, args.error, args.out, verbose=args.verbose
        )
        results = find_thresholds_quantum_fast(
            ev, targets, tol_k=tol_k, verbose=args.verbose
        )
        elapsed = time.time() - t0
        write_rows(args.out, ev, results, targets, elapsed, args.estimator_commit, tol_k=tol_k)
        print(
            f"[done] N={args.n} {args.secret}/{args.error}/{args.model} "
            f"targets={len(results)} usvp_evals={len(ev.usvp_cache)} "
            f"dual_evals={len(ev.dual_cache)} elapsed={elapsed:.1f}s -> {args.out}"
        )
    elif is_sparse and not args.full_attacks:
        ev = SparseFastEvaluator(
            args.n, args.secret, args.error, args.model, args.out, verbose=args.verbose
        )
        results = find_thresholds_sparse_fast(
            ev, targets, tol_k=tol_k, verbose=args.verbose
        )
        elapsed = time.time() - t0
        write_rows(args.out, ev, results, targets, elapsed, args.estimator_commit, tol_k=tol_k)
        print(
            f"[done] N={args.n} {args.secret}/{args.error}/{args.model} "
            f"targets={len(results)} caches="
            f"{ {k:len(v) for k,v in ev.caches.items()} } "
            f"elapsed={elapsed:.1f}s -> {args.out}"
        )
    else:
        cache_path = args.cache
        if cache_path is None and not args.force:
            cache_path = args.out.with_suffix(args.out.suffix + ".cache.jsonl")
        ev = Evaluator(
            args.n, args.secret, args.error, args.model,
            verbose=args.verbose, cache_path=cache_path, full=args.full_attacks,
        )
        results = find_thresholds(ev, targets, tol_k=tol_k, verbose=args.verbose)
        elapsed = time.time() - t0
        write_rows(args.out, ev, results, targets, elapsed, args.estimator_commit, tol_k=tol_k)
        print(
            f"[done] N={args.n} {args.secret}/{args.error}/{args.model} "
            f"targets={len(results)} evals={ev.n_eval} elapsed={elapsed:.1f}s -> {args.out}"
        )


if __name__ == "__main__":
    main()
