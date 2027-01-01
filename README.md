# FHE over root subset field and CKKS experiments

> [!IMPORTANT]
> **Latest version of our paper (December 29, 2026)**
>
> [**Beyond the Cyclotomic Closure: Approximate Fully Homomorphic Encryption over Root-Subset Fields (PDF)**](./12-29-The%20latest%20paper.pdf)
>
> We posted this revision on GitHub because the IACR Cryptology ePrint Archive was temporarily unavailable.
> We will keep this version of the paper unchanged for the time being.

Each experiment contains `code/` and `result/`. Shared code are included in `common/`.

| ID | Experiment | Results |
|---|---|---|
| E1 | Bootstrapping and parameters | [performance.csv](E1-Bootstrapping/result/summary/performance.csv) |
| E2 | Client and homomorphic operations | [basic_means.csv](E2-Basic-Operations/result/summary/basic_means.csv) |
| E3 | Engineering ablation | [ablation_means.csv](E3-Engineering-Ablation/result/summary/ablation_means.csv) |
| E4 | Slot selection and preconditioning | [allocation_means.csv](E4-Slot-Preconditioning/result/summary/allocation_means.csv) |

[E5](E5-Numerical-Verification/) verifies the numerical bounds and error measurements in Appendices C, G and H.

See the [reproduction guide](REPRODUCTION.md) for setup and usage.

Choose the command that matches your goal.

```bash
# Rebuild and check the archived CSVs without rerunning experiments.
bash common/scripts/verify_all.sh

# Run each configuration once with seed 1 to check the full workflow.
bash common/scripts/run_all.sh quick

# Run each configuration ten times with seeds 1–10 and summarize the results.
bash common/scripts/run_all.sh full
```

See [parameter readme](parameter-security-bits-result/README.md) for the estimated security levels (in bits) of our scheme’s parameter sets. (It also contains extensive results beyond those reported in the paper.)

We have [formally verified 69 of the paper’s 71 numbered results in Lean 4](Formalization-Lean/), excluding only Theorems 1 and 2.

---

This project is licensed under the [MIT License](LICENSE).
