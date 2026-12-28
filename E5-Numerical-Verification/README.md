# E5 — Numerical verification

These scripts check numerical results in *Beyond the Cyclotomic Closure*
using public parameters, a row-norm histogram and the archived Group II
measurements. They run offline without generating keys or repeating the
bootstrapping experiments.

| Paper location | Script | What it checks |
|---|---|---|
| Appendix G.3, Table G.1 | [check_evalmod.py](evalmod/check_evalmod.py) | Four EvalMod parameter sets, including the error bounds before and after six squarings |
| Appendices H.3 and H.4 | [check_group_ii.py](noise/check_group_ii.py) | Overflow and precision counts, seeds 2 and 10, stage errors and paired RMS precision losses |
| Appendix H.5, first table | [check_carry.py](noise/check_carry.py) | All eight probability bounds for the fixed key at two values of J |
| Appendix H.5, real Schur errors | [check_real_rows.py](noise/check_real_rows.py) | The 0.816 bound for all root triples with m = 64 and 74 |
| Appendix C.2 | [check_precision.py](noise/check_precision.py) | The rounded Gaussian variance, plus supplementary checks of squaring gains and an example precision budget |

## Run the checks

Run the commands below from this directory. Four scripts use only the
Python 3.9+ standard library. The interval calculation in `check_real_rows.py`
uses SageMath 10.7. Keep assertions enabled. Each script exits with a
nonzero status if a check fails.

```bash
python3 -B evalmod/check_evalmod.py
python3 -B noise/check_carry.py
python3 -B noise/check_precision.py
sage -python -B noise/check_real_rows.py
python3 -B noise/check_group_ii.py
```

Only the last command needs E1. By default it reads
`../E1-Bootstrapping/result` relative to this directory. If E5 is stored
separately, pass the path to the [archived E1 results](https://github.com/Zhaoyang-Liang/There-is-no-tower-to-climb-FHE-over-root-subset-field/tree/4ea8c7a1e099ba3b5d6a1d3e7b9e0818ca264f72/E1-Bootstrapping/result).

```bash
python3 -B noise/check_group_ii.py /path/to/E1-Bootstrapping/result
```

## Inputs and interpretation

- [evalmod_inputs.json](evalmod/evalmod_inputs.json) contains the evaluation
  graphs, integer coefficients, modulus chains and scale parameters.
  The checker includes public coefficient rounding. The bounds exclude
  ciphertext evaluation errors and key errors.
- [rows.csv](noise/rows.csv) records 52,047 distinct squared row norms and
  their multiplicities for 64,824 rows of the Group II key at seed 2.
  The script applies the assumptions in Appendix D.4 and rounds each
  percentage upwards to three decimal places.
- The Group II check reads `detail/rs74_pairs.csv` and the files
  `pairing.json`, `keys.json` and `accuracy.json` in the `rs74-*` and
  `j850-*` directories under `raw/main`. Appendix H.3 includes all 40
  bootstraps. The stage table in H.4 excludes the second bootstrap for
  seed 2 at J = 800. The paired RMS comparison excludes both bootstraps
  of that run, leaving nine pairs at J = 800 and ten at J = 850.
  The predicted loss is 0.155 bits. The measured losses round to
  0.152 and 0.151 bits, respectively.
