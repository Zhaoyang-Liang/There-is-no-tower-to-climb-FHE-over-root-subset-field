#!/usr/bin/env python3
"""Merge per-task CSVs into a long CSV and pivot CSVs."""

from __future__ import annotations

import argparse
import csv
import gzip
import io
import tarfile
from collections import defaultdict
from pathlib import Path

FIELDS = [
    "N", "secret", "error", "model", "target_bits",
    "max_log2_pq", "k_x100", "q_max", "achieved_bits", "binding_attack",
    "primal_usvp_bits", "dual_hybrid_bits", "primal_hybrid_bits", "primal_bdd_bits",
    "x_resolution", "estimator_commit", "sage_version", "elapsed_s", "timestamp",
]


def main():
    here = Path(__file__).resolve()
    root = here.parent.parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--results-dir", type=Path, default=root / "table" / "per_task")
    ap.add_argument("--out", type=Path, default=root / "table" / "maxpq_long.csv.gz")
    ap.add_argument("--pivot-dir", type=Path, default=root / "table" / "pivots")
    ap.add_argument("--by-n-dir", type=Path, default=root / "table" / "by_N")
    args = ap.parse_args()

    merged = {}
    archive = Path(str(args.results_dir).rstrip("/") + ".tar.gz")
    file_count = 0
    if args.results_dir.is_dir():
        sources = sorted(args.results_dir.glob("N*.csv"))
        file_count = len(sources)
        for p in sources:
            try:
                with p.open("r", encoding="utf-8") as f:
                    for row in csv.DictReader(f):
                        key = (
                            int(row["N"]), row["secret"], row["error"], row["model"],
                            int(float(row["target_bits"])),
                        )
                        merged[key] = row
            except Exception as e:
                print(f"[warn] skip {p}: {e}")
    elif archive.is_file():
        with tarfile.open(archive, "r:gz") as tf:
            members = [
                m for m in tf.getmembers()
                if m.isfile() and Path(m.name).name.startswith("N") and m.name.endswith(".csv")
            ]
            file_count = len(members)
            for m in sorted(members, key=lambda x: x.name):
                data = tf.extractfile(m).read().decode("utf-8")
                for row in csv.DictReader(io.StringIO(data)):
                    key = (
                        int(row["N"]), row["secret"], row["error"], row["model"],
                        int(float(row["target_bits"])),
                    )
                    merged[key] = row
    else:
        raise SystemExit(f"error: neither {args.results_dir} nor {archive} exists")
    rows = [merged[k] for k in sorted(merged)]
    args.out.parent.mkdir(parents=True, exist_ok=True)
    if str(args.out).endswith(".gz"):
        out_fh = gzip.open(args.out, "wt", newline="", encoding="utf-8")
    else:
        out_fh = args.out.open("w", newline="", encoding="utf-8")
    with out_fh as f:
        w = csv.DictWriter(f, fieldnames=FIELDS)
        w.writeheader()
        for r in rows:
            w.writerow({k: r.get(k, "") for k in FIELDS})
    print(f"merged {len(rows)} rows from {file_count} files -> {args.out}")

    # Pivot: rows = target_bits, columns = N, per (model, secret, error)
    groups = defaultdict(dict)
    ns_all = set()
    targets_all = set()
    for r in rows:
        variant = (r["model"], r["secret"], r["error"])
        n = int(r["N"])
        t = int(float(r["target_bits"]))
        groups[variant][(t, n)] = r["max_log2_pq"]
        ns_all.add(n)
        targets_all.add(t)
    ns_sorted = sorted(ns_all)
    ts_sorted = sorted(targets_all)

    args.pivot_dir.mkdir(parents=True, exist_ok=True)
    for (model, secret, error), vals in sorted(groups.items()):
        p = args.pivot_dir / f"maxpq_{model}_{secret}_{error}.csv"
        with p.open("w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["target_bits"] + [f"N{n}" for n in ns_sorted])
            for t in ts_sorted:
                w.writerow([t] + [vals.get((t, n), "") for n in ns_sorted])
        print(f"pivot -> {p}")

    # Per-N tables: rows = target_bits, columns = (model, secret, error)
    by_n_groups = defaultdict(dict)
    variants_all = sorted(groups.keys())
    for r in rows:
        variant = (r["model"], r["secret"], r["error"])
        n = int(r["N"])
        t = int(float(r["target_bits"]))
        by_n_groups[n][(t, variant)] = r["max_log2_pq"]
    args.by_n_dir.mkdir(parents=True, exist_ok=True)
    for n, vals in sorted(by_n_groups.items()):
        p = args.by_n_dir / f"maxpq_N{n}.csv"
        with p.open("w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["target_bits"] + [f"{m}__{s}__{e}" for m, s, e in variants_all])
            for t in ts_sorted:
                w.writerow([t] + [vals.get((t, v), "") for v in variants_all])
        print(f"by-N -> {p}")


if __name__ == "__main__":
    main()
