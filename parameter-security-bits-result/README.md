# FHE Max-PQ Estimator

Precomputed lookup tables for LWE/root-subset parameter selection, built on
[lattice-estimator](https://github.com/malb/lattice-estimator) commit `6019056`.
For a given dimension `N`, secret/error distribution, and cost model, the tables
store the maximum `log2(PQ)` meeting a target security level, and support the
inverse query (given `N` and `PQ`, return the estimated security bits).

Cost models: classical `MATZOV`, quantum `ChaLoy21`.

## Current coverage

- `N`: `41664, 43680, 45760, 47905, 50116, 52394, 54740, 57155, 59640, 62196, 64824, 64826`
- `secret`: `ternary`, `gaussian_1.04`, `gaussian_3.19`, `sparse_ternary_128`
- `error`: `dg_1.04`, `dg_3.19`, `dg_3.2`
- `model`: `classical`, `quantum`
- `target_bits`: `80..140` (step 1, 61 values)
- Total: 288 per-task CSVs, 17568 rows

Notation:
- `dg_X`: discrete Gaussian error with standard deviation `X`.
- `sparse_ternary_128`: sparse ternary secret with total Hamming weight 128
  (64 entries of `+1`, 64 entries of `-1`, rest 0).

## Data layout

```
fhe_maxpq/
├── config.json                # parameter grid
├── README.md
├── scripts/                   # sweep, query, manifest, merge, run helpers
└── table/
    ├── maxpq_long.csv.gz      # main long table (gzipped; read directly by query tool)
    ├── by_N/maxpq_N<N>.csv    # one table per N (61 rows x 24 variants)
    ├── pivots/                # one table per (model, secret, error)
    ├── per_task.tar.gz        # 288 raw per-task CSVs (read directly by merge_results)
    ├── paper_points.csv       # 7 fixed paper parameter points
    └── param_eval/            # ad-hoc direct-evaluation results
```

`by_N` columns are named `model__secret__error`; rows are `target_bits`.

## Query tool

```bash
python3 fhe_maxpq/scripts/maxpq_query.py [options] <bits|maxpq> ...
```

Global options: `--m`, `--k` (default 3), `--model`, `--secret`, `--error`,
`--data`. Subcommand option: `--N` (placed after `bits` / `maxpq`).

Defaults: `model=classical`, `secret=ternary`, `error=dg_3.19`.

### Max PQ from m,k and target bits

```bash
python3 fhe_maxpq/scripts/maxpq_query.py \
  --m 64 --secret sparse_ternary_128 --error dg_3.2 \
  maxpq --bits 128
```

`N = C(m,k)` is computed automatically. Use `--N 41664` instead of `--m 64` for
N values without an `(m,k)` mapping (e.g. `64826`). Add `--q` to print the exact
integer `PQ`. For non-exact queries a safety margin is added (`--margin 0.5` by
default; use `--margin 0` to disable).

### Security bits from m,k and PQ

```bash
python3 fhe_maxpq/scripts/maxpq_query.py \
  --m 74 --k 3 --secret sparse_ternary_128 --error dg_3.2 \
  bits --log2pq 1722
```

`--PQ <integer>` can be used instead of `--log2pq <float>`.

Queries outside `[80,140]` or outside the stored `N` range return
`[out_of_range]` (no extrapolation).

## Notes

- Attack set: `primal_usvp`, `dual_hybrid`, `primal_bdd` (minimum over attacks).
- All table rows satisfy `achieved_bits >= target_bits`; `max_log2_pq`
  decreases as target bits increase.
- Fixed paper points: `table/paper_points.csv`.
