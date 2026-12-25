# Reproducing the root-subset and CKKS experiments

## Choose a task

1. **Inspect the published measurements.** Open the CSV files linked in [README.md](README.md). Each suite contains an environment record, raw numerical records, per-run details and aggregates.
2. **Recompute the statistics.** Run the offline check below. This takes no keys, compilers or special CPU instructions.
3. **Run the experiments.** Use a dedicated server, check the host, run the quick test, then run the full protocol in its own workspace. For a hardware port, read [Instructions for AI Assistants](#instructions-for-ai-assistants) before changing anything.

The archive contains measured records from the original runs. The launch scripts reconstruct the working directories on another host. They do not use the archived results as substitutes for computation. Keep the archive read-only and give the runner a separate writable volume.

## Offline check

Start in the directory containing this file. The CSV check uses Bash and the Python standard library. Use CPython 3.12 with assertions enabled. If necessary, set `PYTHON` to the absolute path of the interpreter. Do not use `-O` or `PYTHONOPTIMIZE`.

```bash
export PYTHON="$(command -v python3)"
"$PYTHON" -c 'import sys; print(sys.executable, sys.version)'
bash common/scripts/verify_all.sh
# Optional export to a new, unused directory
bash common/scripts/verify_all.sh --output "$PWD/../recomputed"
```

The command rebuilds records in a temporary directory, validates the expected populations and joins, and compares the resulting 42 CSV files with the archive. Text must match. Numeric comparisons allow relative error 1e-11 or absolute error 1e-12. A successful check ends with `Checked every cell in 42 CSV files.` This tests data processing. Fresh measurements will vary in time and can vary numerically across machines.

The archive holds compact JSON records and CSVs. It omits key files, ciphertexts, large matrices, compiled objects, traces of every memory access and large intermediate arrays. Matching identifiers in the archived records preserve equality across related trials. They are local labels. New runs compute their own consistency checks. Compare related records within a run, never compare a new identifier literally to an archived label. Some public-plan and runtime checks in source require their original reference values.

## Host requirements

| Resource | Reference run | Guidance for a new run |
|---|---|---|
| CPU | 48 virtual CPUs on an Intel Xeon Gold 6240R, one NUMA node | Reserve 48 logical CPUs exclusively. Verify the actual affinity and quota inside the job. |
| Architecture | Linux x86-64 KVM | The current native kernels require AVX2, FMA, AVX-512 F, DQ, BW and VL exposed to the guest. |
| Memory | 147 GiB RAM, no swap | Prefer about 250 GB RAM. Leave headroom for file pages, native workspaces and other allocations. |
| Disk | 100 GiB volume | Prefer at least 100 GiB local SSD space. The trial guard checks for 38 GiB free after staging the build. |
| OS | Ubuntu 22.04, kernel 5.15.0-60-generic | Linux with cgroup v2 CPU, I/O and memory accounting, Bash, GNU tools and a local filesystem supporting locks, symlinks and executable files. |
| Tools | Go 1.25.5, GNU C++ 11.4.0, CPython 3.12.16 | Match Go exactly. Use GCC and G++ with C++17, OpenMP and the standard GMP development headers and library. Match Python 3.12 and the pinned Python packages. |

Check the actual allocation. The largest sampled anonymous footprint among the recorded E1 and E4 processes was about 131 GiB. The 120 GiB availability gate only catches obvious shortages. A cgroup capped at 120 GiB may still run out of memory. Do not put active material on a RAM disk. Do not assume that unused disk can replace RAM. Disable competing jobs and avoid swapping during timing. Reserve locked-memory allowance of at least 512 MiB. A process limit of 8192 and a file descriptor limit of 65536 are reasonable starting points.

The sum of recorded process times was about 8.67 hours for E1, 0.35 for the original E2 measurements, 7.66 for E3 and 7.45 for E4. These sums omit the two separate E2 client passes, compilation and some housekeeping. Budget more than a day for a full run on comparable hardware. The quick test uses full-size inputs for one seed and may take several hours.

## Software setup

All project changes ship as source. `common/dependencies/vendor/` contains the Go dependency tree, including the parallel modifications to Lattigo v6.2.0. Keep its license and notice files. The builds use `-mod=vendor`, `GOPROXY=off`, `GOWORK=off` and `GOTOOLCHAIN=local`. No Go module download, upstream checkout, separate Lattigo installation or patch application is needed. Do not run `go get`, `go mod tidy` or `go mod vendor` here. They can replace the modified code.

The Python modules are loaded directly from the workspace. The C++ kernels and Go shared libraries are compiled there. No project library is installed globally. The five standard Python packages are pinned in [requirements.txt](common/dependencies/requirements.txt). Use a matching existing environment or prepare an isolated environment once. A host with these stock tools and packages can build and measure offline.

```bash
go version
g++ --version
python3.12 -m venv "$HOME/rs-bench-env"
export PYTHON="$HOME/rs-bench-env/bin/python"
"$PYTHON" -m pip install -r common/dependencies/requirements.txt
# For an offline server, use a local wheel directory with --no-index --find-links.
export ART_WORK="$HOME/rs-bench-work"
bash common/scripts/plan.sh quick
bash common/scripts/plan.sh full
```

Use a private work directory with a simple absolute path, ideally without spaces. Keep it outside this archive. Set `PATH` so that `go`, `gcc`, `g++` and `c++` resolve to the intended toolchain. The scripts use `PYTHON` when set and otherwise resolve `python3`. A standard system GMP installation is sufficient. The optional Homebrew lookup in the legacy loader is a fallback and does not require Homebrew.

## Configuration and protocol

The machine and scientific fields are separate in [config.json](common/config.json). To change the host configuration, copy this file outside the archive and edit only `machine`.

```bash
export ART_CONFIG="$HOME/rs-bench-machine.json"
cp common/config.json "$ART_CONFIG"  # once, before editing the copy
```

| Machine field | Default | Meaning |
|---|---:|---|
| `workers` | 48 | Number of logical CPUs in the allowed set, from 1 to 48. The runner binds to the first requested CPUs in that set. Lower counts are ports requiring validation. |
| `build_jobs` | 4 | Parallelism during compilation only. Reduce this on a smaller build machine. |
| `stage_timeout_seconds` | 5400 | Time limit per controlled subprocess. Raise it for slower hardware before starting. |
| `allow_busy_host` | false | A trial waits up to about ten minutes when another visible process has more than 250 MiB resident. Keep this guard for formal runs. |
| `drop_host_caches` | false | Host-wide page-cache reset. The reference host used true. See below. |

**Cold starts.** Each trial starts with fresh per-trial material in either mode. No generated keys are shared across seeds, profiles or suites. Material may be reused across linked calls and levels of a single trial. A new process by itself does not empty the OS page cache. The reference runs used an exclusive VM and additionally synchronized writes and dropped host caches at phase boundaries. The portable default leaves host caches alone. To match the original policy, set `drop_host_caches` to `true` only on an authorized, dedicated host with write access to `/proc/sys/vm/drop_caches`. This affects the entire host. Otherwise keep it false and report the difference. Never simulate a cold reset by deleting unrelated files.

Preserve `protocol`, the parameter files, constructor code, sampling rules and stage boundaries. The seeds are public benchmarking inputs. Never use these test keys with private data. The protocol uses sparse secrets of weight 128, no temporary sparse key, and Gaussian parameter 3.2. The real and imaginary message components are independently sampled in the interval [−0.3, 0.3]. Matching seeds use a common ordered prefix of the input vector when payloads differ.

| Suite | Profiles or passes | Quick | Full |
|---|---|---:|---:|
| E1 | Eight main profiles | 8 | 80 |
| E2 | Two basic profiles plus two separate client passes | 4 | 40 |
| E3 | Four engineering changes | 4 | 40 |
| E4 | Four slot policies | 4 | 40 |
| Total | Including the client passes | 20 | 200 |

There is no warm-up or alternation. Each profile runs consecutively over seed 1 in quick mode or seeds 1 through 10 in full mode. Full mode starts again at seed 1. A quick run never supplies a trial to full mode. The archive contains 180 committed main, basic and ablation trials plus 20 client passes. These counts differ from the number of bootstrap calls, operation rows and process phases.

## Launch and monitor

### Foreground

Run the check from the same job or service that will do the measurements. If the accounting group is missing `io.stat`, use the service option below. No job is started by `plan.sh` or `check_environment.sh`.

```bash
bash common/scripts/check_environment.sh
bash common/scripts/build.sh quick       # optional, automatically built on first run
bash common/scripts/run_all.sh quick
# Review the quick report first, then run
bash common/scripts/run_all.sh full
```

To run one suite, choose one of the following instead. Within one workspace and mode, completed trials are skipped. E3 ensures a fresh E1 `rs10` reference exists for each seed. E4 does the same for `rs64`. The E1 reference is counted only once. E2 can run independently and creates its client comparison inputs locally.

```bash
bash E1-Bootstrapping/code/run.sh quick
bash E2-Basic-Operations/code/run.sh quick
bash E3-Engineering-Ablation/code/run.sh quick
bash E4-Slot-Preconditioning/code/run.sh quick
```

### Dedicated systemd service

A normal SSH session may share resource counters with other processes or lack the I/O controller. On an authorized Linux system with systemd, the wrapper requests its own resource accounting and runs under the calling user and group. It never invokes sudo. It needs permission to create a transient system service. Ask the administrator to provide an equivalent job scope if that is unavailable. Use a trusted account and source directory.

```bash
bash common/scripts/service.sh check
bash common/scripts/service.sh build quick   # optional
bash common/scripts/service.sh all quick
# After reviewing quick results, start the full queue
bash common/scripts/service.sh all full
```

`check` and `build` wait for completion. The measurement commands return after submission. Copy the printed unit name, follow it with `journalctl -fu UNIT.service`, and inspect the history with `journalctl -u UNIT.service`. A detached service can continue after SSH disconnects. Its unit may disappear after completion. Check the journal, committed files and exported report before declaring success. Replace `all` with `E1`, `E2`, `E3` or `E4` for a single suite. Do not start both foreground and service runners.

### Files created by a run

The runner locks `ART_WORK/.lock`. Do not use separate work roots to run concurrent benchmarks on one host. When unset, `ART_WORK` defaults to `artifact-runs` next to the archive. The full queue runs E1, E2, E4 and E3 in that order. It builds from source once per mode. Inside `ART_WORK/quick` or `ART_WORK/full`:

- `settings.json` and `host.json` record the selected configuration, interpreter, CPU affinity, package and compiler versions. `ready` and `built` mark setup and build completion.
- `final10/results/` contains E1. `final10/basic/results/`, `final10/ablation/results/` and `final10/allocation/results/` contain E2, E3 and E4 respectively. The internal name `final10` is retained for compatibility even in quick mode.
- Each profile and seed has a directory such as `rs74-2/`. Read `success.json` and follow its `attempt` field to the numbered directory. That directory holds phase records, fine timers and a log. Read `failure.json` if an attempt fails. A commit means the measurement and checks finished. A numerical failure may be a valid measured outcome.
- E2 client measurements are written separately in `final10/codec/data/` and `final10/crypt/data/`. A file is committed at the end of its checks. The E2 basic counter alone does not prove completion of both passes.
- Each queue has a `progress.json` with its latest stage. Count commits for the profiles you selected. The reference profiles may share a directory with other E1 results.
- The runner exports a new `quick-report-<timestamp>/` or `full-report-<timestamp>/` under `ART_WORK`. The report contains suite IDs with `summary/` and `detail/`. A partial suite run reports the committed populations in that workspace. Inspect `coverage.csv`, `runs`, `n` and `complete` before quoting results.

```bash
# Example after setting ART_WORK and PYTHON as above
find "$ART_WORK/full/final10" -name success.json | wc -l
find "$ART_WORK/full/final10/codec/data" "$ART_WORK/full/final10/crypt/data" -name 'rs10-*.json' | wc -l
# Re-export a completed workspace to a new directory without rerunning any trial
"$PYTHON" -B common/scripts/report.py --live "$ART_WORK/full" --output "$ART_WORK/review"
```

For a complete full queue expect 180 commits and 20 client files. For quick mode expect 18 and 2. CSV regeneration requires the matching client passes and paired controls. Wait for them to finish before exporting. For transfer, first copy only the report and the two environment files. If a measurement needs investigation, retrieve the relevant small JSON files from its committed attempt. Do not transfer the whole workspace.

### Recovery

1. Check whether the service is still active. Let the existing worker finish if it is healthy. An apparent stall can be key generation, public table construction, a resource wait or an actual timeout.
2. Read the last phase, exit code and failure record. Inspect `memory.events` for an out-of-memory kill, available disk space and the cgroup CPU limit. Avoid simultaneous benchmark or maintenance jobs.
3. When the old job and all its workers have stopped, rerun the same command with the same settings and work root. The runner skips committed seeds and uses a new attempt for incomplete trials. The basic driver allows two attempts per invocation. If only report generation failed, use `report.py --live`.
4. Scratch cleanup is restricted to the runner's own marked trial directories. If a marker is missing or a setup is incomplete, preserve the failed directory for diagnosis and use a new work root. Never delete reference records or other projects to make space.
5. Start a new root after a code, compiler, configuration or host change. The runner checks configuration and host metadata on resume, but cannot detect every source edit. Keep alternative runs separate and document which run produced each final CSV.

## Reading the results

### E1 — bootstrapping

Use [parameters.csv](E1-Bootstrapping/result/summary/parameters.csv) for logged scales, moduli and level. All parameter logarithms are base two. `slots` counts active complex values, even when the ring could hold more. `logPQ` describes the full modulus product. `logQin` and `logQout` describe the ciphertexts at the endpoints. For reconstruction use the original constructor and files in `common/parameters/`. In particular `rs10` takes its starting plan from `74.json` and constructs its ten-level chain in `common/core/m74-pilot/next/depth10/keymake.py` and its dependencies. The two Group II variants share basic parameter sizes.

| Group | Profile | Method | Dimension | Active slots | Output levels | Calls per trial |
|---|---|---|---:|---:|---:|---:|
| I | std15 | CKKS | 32768 | 16384 | 1 | 2 |
| I | rs64 | Ours | 41664 | 20832 | 1 | 2 |
| I | fit16 | CKKS | 65536 | 20832 | 3 | 2 |
| II | wide16 | CKKS | 65536 | 32412 | 3 | 2 |
| II | rs74 | Ours, J = 800 | 64824 | 32412 | 1 | 2 |
| II | j850 | Ours, J = 850 | 64824 | 32412 | 1 | 2 |
| III | ck10 | CKKS | 65536 | 32412 | 10 | 1 |
| III | rs10 | Ours | 64824 | 32412 | 10 | 1 |

The first six profiles bootstrap, square the result and add 0.05, then bootstrap again. Compare each output to its own plaintext target. The last two profiles perform **one** bootstrap returning ten levels. The different dimensions, payloads and scales are deliberate. Do not describe every pair as parameter-identical.

**Which population?** [main_calls.csv](E1-Bootstrapping/result/detail/main_calls.csv) preserves 140 call records. [main_means.csv](E1-Bootstrapping/result/summary/main_means.csv) describes the original population. [performance.csv](E1-Bootstrapping/result/summary/performance.csv), [transforms.csv](E1-Bootstrapping/result/summary/transforms.csv) and [checkpoints.csv](E1-Bootstrapping/result/summary/checkpoints.csv) use the reporting population. The two J variants require both guards to pass and neither call to have negative precision. A positive value below ten bits by itself does not exclude a trial.

For `rs74` seed 2 the second maximum carry was 814, outside J = 800, and the second precision was negative. Both calls of that chain stay in the raw and all-run records. The conditional mean uses nine seeds and 18 calls. The J = 850 run uses a corresponding approximation and all ten seeds. Its matched second carry for seed 2 was 477. The two chains may diverge after the first call. Never replace the failed J = 800 observation with a J = 850 value. Use `rs74_population.csv` for inclusion flags, `rs74_diagnostics.csv` and `rs74_pairs.csv` for paired evidence, and `rs74_outcomes.csv` and `rs74_sensitivity.csv` to compare all, eligible and paired populations. The conditional main summaries cover 138 calls.

**Timing ledger.** Match records by profile, seed and, where applicable, call or cycle. `processes.csv` includes startup, I/O and teardown. `intervals.csv` contains the finer operations and their purpose. Timers may be nested. Never add a parent interval to its children. `rounds.csv` and `main_resources.csv` summarize the trial. `main_checkpoints.csv` records the input, output and intervening states. Empty cells mark unavailable or inapplicable fields.

- `keygen_s` measures the actual key computations per trial, including applicable public, secret, evaluation and relinearization keys. Serialization, loading, writing and explicit cache control are separate. `key_gib` is the serialized evaluation payload in units of 2³⁰ bytes.
- `prep_s` includes initial construction and expansion of evaluation material. `recurring_s` records repeated preparation, including rebuilding projected keys or weights where applicable. It can be substantial for `rs10`. Keep it visible when discussing real elapsed cost.
- `total_s` is the core time for one bootstrap. It excludes both preparation classes, key generation, explicit I/O, the intermediate square and addition, decoding, verification and analysis. For an end-to-end cost use process and cycle records. Do not multiply the core timer alone by the number of calls and describe it as elapsed runtime.
- ModRaise includes the entry handling and lift. CKKS includes packing, scale adjustment, raising and unpacking. For Ours, CtS sums F1–F3 and StC sums B1–B3. The continuous 74 case separates entry and lift from F1. EvalMod is timed separately. `unassigned_s` preserves the difference between the parent and the four stage totals.
- `counter_flags.csv` retains intervals with relevant I/O or page-fault counters. A timer with no explicit file operation may still incur page faults. Keep the clean and mixed intervals. Do not subtract guessed I/O costs.
- CPU seconds divided by wall seconds gives the average number of busy logical CPUs for that interval. Divide by the configured worker count and multiply by 100 for utilization. Distinguish process CPU time from cgroup totals. File cache, anonymous memory, mapped pages and process RSS are different quantities. Sampling can miss short peaks.

**Arithmetic.** Let S be active complex slots, L the output level, b the output log scale and T the measured core seconds. Precision p is the negative base-two logarithm of the largest absolute complex error over the active slots for that call. Time per active slot in microseconds is `10^6 T / S`. The reported throughput metric is `S L b p / (10^6 T)` in Mbps. This is the study's weighted throughput metric. Throughput is undefined for a negative p. Compute each ratio per call and then average. Average key generation and preparation once per included trial. `main_dispersion.csv` reports variation across runs.

### E2 — basic operations

Use [basic_means.csv](E2-Basic-Operations/result/summary/basic_means.csv). The six combinations of method and level each have ten reported operations. `mean_s` and `sample_sd_s` are in seconds. `table_mean` is in milliseconds. Recompute from unrounded seconds. [basic_operations.csv](E2-Basic-Operations/result/detail/basic_operations.csv) contains the 600 individual measurements and derived totals. Filter by profile, seed, level and operation. The `batch` field identifies their source.

1. Use the Group III cases with 32,412 active messages. Test levels 10, 5 and 1 separately. The operation test uses a scale near 2³⁵ at the working level. This differs from the initial input of the ten-level bootstrap.
2. Keep the CKKS client records from the basic run. For Ours, take Encode and Decode from `raw/codec` and Encrypt and Decrypt from `raw/crypt`. Both passes are matched by seed and input. The original basic records remain for verification. Do not average original and replacement client timings together.
3. Decode in the separate codec pass acts on the freshly encoded plaintext. CKKS uses the plaintext produced by decryption. Avoid treating those accuracy checks as identical end-to-end noise tests.
4. Add and MulPlain are separate tests. Total is Mul + Relin + Rescale, including each once. The level after this chain is one lower and the log scale should be within 0.01 of 35. See [basic_checks.csv](E2-Basic-Operations/result/detail/basic_checks.csv) for the numerical checks.
5. The basic process ledger describes stage, keys and run. Client pass timing details are in their own JSON files. Blank process fields mean the original measurement did not record that counter.

### E3 — engineering ablation

Start with [ablation_means.csv](E3-Engineering-Ablation/result/summary/ablation_means.csv) and [ablation_pairs.csv](E3-Engineering-Ablation/result/detail/ablation_pairs.csv). Each row compares one removal with the same seed of E1 `rs10`. A positive time difference means the removal took longer. These changes are applied independently.

| Variant | Change |
|---|---|
| `rs_digits` | Disable the direct digit split. |
| `rs_diagonal` | Use the reference diagonal evaluation path in place of precomputed diagonal spectra. |
| `rs_moves` | Disable memoization of moved values. |
| `rs_weights` | Rebuild B2 weights previously shared with B1. |

Check the matching records, `output_match` and the core, setup and recurring differences separately. The archived 40 comparisons all matched their reference outputs. Recomputing weights may change recurring preparation without materially changing the core timer. A numerical mismatch on another machine must be investigated and reported. Do not replace that measurement with a faster retry.

### E4 — slot preconditioning

Read [allocation_means.csv](E4-Slot-Preconditioning/result/summary/allocation_means.csv) together with [allocation_counts.csv](E4-Slot-Preconditioning/result/detail/allocation_counts.csv). The reference is E1 `rs64`. The name `allocation` in code refers to the slot policy, applied around bootstrapping. The theoretical number of complex slots stays at 20,832.

| Variant | Active slots | Change |
|---|---:|---|
| `rs_cut` | 3,052 | Apply the original row-norm cutoff of 384 and a constant gain of 1/16. |
| `rs_uniform` | 20,832 | Activate every slot at the same constant gain of 1/16. |
| `rs_equal` | 20,832 | Retain the phases and use one magnitude matched to the design envelope. |
| `rs_round` | 20,832 | Retain the slot-dependent target and stop after ordinary integer rounding. |

The cutoff deliberately changes the encoded payload. Match the reference vector, seed and key for that comparison, allowing the ciphertext to differ. For the full-slot variants also check the paired input ciphertext. Count a slot as passing a checkpoint when its absolute error is at most 2⁻¹⁰. The joint count measures the intersection of slots passing both calls. It cannot be recovered by taking the smaller marginal count. A mean number of successful slots may be fractional. Use `joint_known` and `split_known` for the number of observations supporting each breakdown. For two archived reference seeds, the joint total is known but its split across the old and restored sets is missing. Leave the corresponding split unavailable.

## Instructions for AI Assistants

When asked to reproduce the results, use this order. Return the selected host settings, commands, completed counts, report path and any discrepancies to the researcher.

1. **Determine the requested scope.** Rebuilding CSVs, running a quick test and measuring all ten seeds are different tasks. Begin with the offline check. Do not launch a day-long queue for a request to inspect data. Keep the original `result/` directories unchanged.
2. **Inspect the real execution context.** Record the output of the commands below inside the intended allocation. On a VM the guest may hide CPU instructions. In a container the CPU and memory quotas can be far smaller than the host totals. Inspect parent cgroups as well as the current one.

```bash
uname -a
lscpu
nproc
grep -E 'Cpus_allowed_list|Mems_allowed_list' /proc/self/status
grep -E 'MemTotal|MemAvailable|SwapTotal|SwapFree' /proc/meminfo
cat /proc/self/cgroup
ulimit -l
df -h "$HOME"
go version
g++ --version
"$PYTHON" -c 'import sys; print(sys.executable, sys.version)'
bash common/scripts/check_environment.sh
```

3. **Keep local modifications.** `common/core/` contains the shared ring and transform implementations. `common/dependencies/vendor/` is the exact Go source tree to compile. `common/scripts/build.py` constructs the runtime layout and links each Go module to that tree. Its `native.json` maps output libraries to C++ sources. `E1-Bootstrapping/code/src/task.sh` selects profile-specific paths. The ablation suites inherit E1 and overlay their own `code/overrides/`. Do not install the project into a Python environment, replace Lattigo with a stock module or download another implementation. Never copy a previously compiled shared object to a different processor.
4. **Adapt paths in the launcher.** Set `PYTHON`, `ART_CONFIG`, `ART_WORK` and `PATH` before launching. The runner populates `ART_ROOT` and the per-trial `JOB` and `RECORD` paths. The compatibility names `m74-pilot`, `dense-key-test` and `final10` are local directories. They need no external checkout. Edits to generated work files disappear on reconstruction. Make any necessary port in a separate copy of the source and record the change.
5. **Adapt scheduling conservatively.** For fewer CPUs, first set `machine.workers` and raise the timeout if needed. For more than 48, prefer an explicitly pinned 48-CPU subset with a documented physical-core and NUMA layout. The build specializes known thread settings and accounting denominators. Do not globally replace the number 48. It also occurs in mathematical constants, transform labels and prime sizes. Check the effective affinity, `GOMAXPROCS`, `RS_TEAM`, OpenMP and utilization denominators on a pilot. Keep BLAS single-threaded where the outer algorithm supplies parallelism. Treat new CPU counts as a different performance environment.
6. **Check native compatibility.** A missing AVX-512 feature is a real porting issue. Inspect `common/scripts/build.py`, `common/scripts/native.json` and the referenced intrinsics first. The current build uses native CPU targeting, OpenMP and controlled floating-point contraction. Removing a feature check or enabling fast math is insufficient. Prefer a compatible host. A replacement kernel requires functional comparisons and a separate label in results.
7. **Preserve memory and timing semantics.** Keep fresh trial directories and the original within-trial reuse. A different batching scheme can change recurring costs. Do not reduce slot count, change the modulus chain, skip verification, disable fault tracking or move work across timer boundaries to fit a host. Use a larger server or explicitly report the altered experiment. Never clear another project's cache or kill its workers.
8. **Check the quick run before full measurement.** Look for 18 commits, two client files, all eight E1 profiles and 14 E1 calls. Check six E2 level records and 60 operation aggregates, four E3 output agreements and four E4 comparisons. Check output levels, scale, carry flags, per-stage sums, missing counters and decoded errors. A single seed cannot estimate run-to-run variation.
9. **Preserve unexpected outcomes.** A numerical observation below ten bits is data. A negative precision, guard violation or output disagreement needs a separate explanation. Preserve the input, profile, seed, original result and any follow-up result separately. Keep the predefined J comparison intact. Record a timeout, crash or absent commit as incomplete until recovery.
10. **Audit and deliver.** For the full queue check all 180 commits, both sets of ten client files and the 140 E1 calls before exclusions. Verify all 40 E3 pairs and all 40 E4 comparisons. Distinguish ordinary timing variation from missing or mismatched measurements. Retain the compact records, machine settings, host metadata, run command and analysis output. Keep large intermediates on the compute host. Supply only the requested summaries and supporting records.

### Troubleshooting

| Symptom | First checks |
|---|---|
| Missing `io.stat` or unreliable process counters | Use the dedicated service or a scheduler scope with cgroup v2 accounting. Check from inside that scope. |
| A Go package appears to be missing | Confirm the complete vendor tree, Go 1.25.5, the workspace links and `-mod=vendor`. Rebuild in a new workspace. |
| Python imports a different module | Confirm the interpreter and versions. Start from the wrapper with a clean environment. Avoid a user-supplied `PYTHONPATH`. |
| `resource conflict` or space limit | Inspect the listed processes and available RAM. Use another time window or more space. Never stop unrelated jobs automatically. |
| Public map or pairing check fails | Preserve the failed attempt. Check the profile, staged overrides, numerical toolchain, input vector and seed. Do not turn off the assertion. |
| A report is incomplete | Check the mode, commits, reference profile and client files. Re-export from a complete workspace. Do not fill missing cells from the archive. |
| Results differ after migration | Compare worker sets, cache policy, CPU model, native compiler flags, NUMA placement and timer boundaries before attributing the difference to an algorithm. |
