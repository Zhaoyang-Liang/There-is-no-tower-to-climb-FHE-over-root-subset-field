#!/usr/bin/env python3
"""Merge cache jsonl files with the same basename from multiple directories."""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
from pathlib import Path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--exclude-dir", type=Path, default=None,
                    help="directory in which to skip existing files (keeps originals)")
    ap.add_argument("dirs", nargs="+", type=Path)
    args = ap.parse_args()

    groups = defaultdict(list)
    for d in args.dirs:
        if not d.exists():
            continue
        for p in d.glob("N*.cache.jsonl"):
            groups[p.name].append(p)

    args.out_dir.mkdir(parents=True, exist_ok=True)
    for name, paths in sorted(groups.items()):
        meta = None
        records = {}
        for p in paths:
            lines = p.read_text(encoding="utf-8").splitlines()
            if not lines:
                continue
            try:
                h = json.loads(lines[0])
            except Exception:
                continue
            if "meta" not in h:
                continue
            if meta is None:
                meta = h
            elif h.get("meta") != meta.get("meta"):
                print(f"[warn] meta mismatch in {p}; skipping")
                continue
            for line in lines[1:]:
                line = line.strip()
                if not line:
                    continue
                try:
                    rec = json.loads(line)
                    k = int(rec["k"])
                except Exception:
                    continue
                # keep last seen (later source wins)
                records[k] = rec
        if meta is None:
            continue
        out = args.out_dir / name
        with out.open("w", encoding="utf-8") as f:
            f.write(json.dumps(meta) + "\n")
            for k in sorted(records):
                f.write(json.dumps(records[k]) + "\n")
        print(f"{name}: sources={len(paths)} records={len(records)}")
    print(f"merged -> {args.out_dir}")


if __name__ == "__main__":
    main()
