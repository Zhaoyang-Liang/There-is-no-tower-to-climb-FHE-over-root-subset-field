#!/usr/bin/env python3
"""Generate a task manifest TSV for maxpq_sweep.py."""

from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve()
PROJECT_ROOT = HERE.parent.parent


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--config", type=Path, default=PROJECT_ROOT / "config.json")
    ap.add_argument("--ns", type=str, default="", help="comma-separated N subset")
    ap.add_argument("--secrets", type=str, default="", help="comma-separated secret subset")
    ap.add_argument("--errors", type=str, default="", help="comma-separated error subset")
    ap.add_argument("--models", type=str, default="", help="comma-separated model subset")
    ap.add_argument("--targets", type=str, default="", help="optional comma-separated target override")
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    ns = [int(x) for x in args.ns.split(",") if x.strip()] if args.ns else list(cfg["n_list"])
    secrets = [x.strip() for x in args.secrets.split(",") if x.strip()] if args.secrets else list(cfg["secrets"])
    errors = [x.strip() for x in args.errors.split(",") if x.strip()] if args.errors else list(cfg["errors"])
    models = [x.strip() for x in args.models.split(",") if x.strip()] if args.models else list(cfg["models"])
    targets = (
        [int(x) for x in args.targets.split(",") if x.strip()]
        if args.targets
        else list(cfg["targets"])
    )
    targets_s = ",".join(str(t) for t in targets)

    rows = []
    idx = 0
    for n in ns:
        for secret in secrets:
            for err in errors:
                for model in models:
                    out_rel = f"results/N{n}__{secret}__{err}__{model}.csv"
                    rows.append(
                        {
                            "task_index": idx,
                            "n": n,
                            "secret": secret,
                            "error": err,
                            "model": model,
                            "targets": targets_s,
                            "out": out_rel,
                        }
                    )
                    idx += 1

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(
            f,
            fieldnames=["task_index", "n", "secret", "error", "model", "targets", "out"],
            delimiter="\t",
            lineterminator="\n",
        )
        w.writeheader()
        w.writerows(rows)
    print(f"wrote {len(rows)} tasks -> {args.out}")


if __name__ == "__main__":
    main()
