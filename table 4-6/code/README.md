# Tables 4–6

Run commands here. Requires Python 3.12, a C++17 compiler and GMP headers/libraries (`g++ libgmp-dev` on Debian/Ubuntu).

```sh
python -m pip install -r requirements.txt
python runtime.py
```

Full runs need Linux x86-64 extended precision and server resources. The original nodes had 187.5 GiB RAM; evaluation keys occupy 18.76 GiB. `--jobs 5` runs up to five four-thread jobs. Timings depend on hardware, scheduling and the compilation cache.

## Generate tables from saved records

```sh
python report.py
```

Writes CSV and Markdown to `../result/`. This does not rerun FHE.

## Run Tables 4–5 from scratch

```sh
python prepare.py all --bundle work/bundle
python experiment.py run --bundle work/bundle --output runs/bootstrap --jobs 5
python diagnose.py --bundle work/bundle --run runs/bootstrap
python report.py --run runs/bootstrap
```

Runs bootstrap, `z*z + 0.05`, then bootstrap with the same keys. Sampling uses a fixed research seed. Use new bundle and run paths.

## Run Table 6

Uses the bundle above and checks that both F2 implementations give identical outputs:

```sh
python experiment.py compare --bundle work/bundle --output runs/f2 --jobs 5
python report.py --comparison runs/f2
```

The comparison changes core counts and kernels together, not only partitioning.

## Small test

```sh
python prepare.py all --bundle work/small --smoke
python experiment.py run --bundle work/small --output runs/small --jobs 1
python diagnose.py --bundle work/small --run runs/small
```

Uses `m=8`, not the paper parameters. Small tests pass; the full `m=64` run has not been repeated after packaging.
