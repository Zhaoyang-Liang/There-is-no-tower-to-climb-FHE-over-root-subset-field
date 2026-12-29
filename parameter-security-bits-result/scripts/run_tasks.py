#!/usr/bin/env python3
"""Run manifest tasks locally with a process pool (used on the VM)."""

from __future__ import annotations

import argparse
import csv
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve()
PROJECT_ROOT = HERE.parent.parent


def read_manifest(path: Path):
    with path.open("r", encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", type=Path, required=True)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--python", type=str, required=True, help="Sage python executable")
    ap.add_argument("--log-dir", type=Path, default=PROJECT_ROOT / "logs")
    ap.add_argument("--force", action="store_true")
    args = ap.parse_args()

    rows = read_manifest(args.manifest)
    args.log_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PYTHONPATH"] = str(PROJECT_ROOT / "src") + ":" + env.get("PYTHONPATH", "")
    env["ESTIMATOR_COMMIT"] = env.get("ESTIMATOR_COMMIT", "6019056")
    env["LC_ALL"] = "C"
    env["LANG"] = "C"

    script = PROJECT_ROOT / "scripts" / "maxpq_sweep.py"

    todo = []
    for row in rows:
        out = PROJECT_ROOT / row["out"]
        if out.exists() and not args.force:
            try:
                with out.open("r", encoding="utf-8") as f:
                    got = {int(float(r["target_bits"])) for r in csv.DictReader(f)}
                want = {int(float(x)) for x in row["targets"].split(",") if x.strip()}
                if want.issubset(got):
                    print(f"[skip] {out}", flush=True)
                    continue
            except Exception:
                pass
        todo.append(row)

    print(f"total={len(rows)} todo={len(todo)} workers={args.workers}", flush=True)

    running = []  # (proc, row)
    pending = list(todo)
    rc_all = 0
    while pending or running:
        while pending and len(running) < args.workers:
            row = pending.pop(0)
            log_path = args.log_dir / f"task{int(row['task_index']):03d}_N{row['n']}_{row['secret']}_{row['error']}_{row['model']}.log"
            log_f = log_path.open("w", encoding="utf-8")
            cmd = [
                args.python,
                str(script),
                "--n", row["n"],
                "--secret", row["secret"],
                "--error", row["error"],
                "--model", row["model"],
                "--targets", row["targets"],
                "--out", str(PROJECT_ROOT / row["out"]),
                "--x-tol", "0.01",
            ]
            proc = subprocess.Popen(cmd, stdout=log_f, stderr=subprocess.STDOUT, env=env)
            running.append((proc, row, log_f, log_path))
            print(f"[start] task={row['task_index']} N={row['n']} {row['secret']}/{row['error']}/{row['model']} -> {log_path.name}", flush=True)
        time.sleep(2)
        next_running = []
        for proc, row, log_f, log_path in running:
            rc = proc.poll()
            if rc is None:
                next_running.append((proc, row, log_f, log_path))
            else:
                log_f.close()
                if rc != 0:
                    rc_all = 1
                    print(f"[fail] task={row['task_index']} rc={rc} log={log_path}", flush=True)
                else:
                    print(f"[done] task={row['task_index']} N={row['n']} {row['secret']}/{row['error']}/{row['model']}", flush=True)
        running = next_running
    sys.exit(rc_all)


if __name__ == "__main__":
    main()
