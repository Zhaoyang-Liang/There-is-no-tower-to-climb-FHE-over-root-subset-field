# Root-subset fields — Lean verification artifact

The entry point is `Artifact.lean`. See [Index.md](Index.md) for the paper correspondence,
including unnumbered proofs U01–U35 and five supplemental entries. Theorems 1 and 2
are outside the scope of this artifact. Neither is supplied as an axiom.
The main accuracy and precision bounds are conditional results. The artifact
does not certify empirical sampling assumptions, software performance or security.

## Reproduction

Install Lean via elan. Open a terminal in the `Formalization-Lean/` directory and run the following commands.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command retrieves precompiled Mathlib dependencies and is optional.
A fresh environment needs access to the toolchain and the public dependencies
pinned in `lean-toolchain` and `lake-manifest.json`. No private packages, external
experiment directories or Python scripts are required. Audit.lean checks the
indexed names and the axioms of all local declarations. The allowed axioms
are propext, Classical.choice and Quot.sound.

The article modules are in Artifact/Article. Supporting lemmas are in
Artifact/Support. To inspect individual declarations, open a Lean file in
this project, import Artifact and use #print or #print axioms on a name
from Declarations.txt. The four scalar approximation cases use the exact
constants embedded in the certificate modules. Their verification does not
require rerunning any experiments.

## Provenance

Mathlib is a separate dependency under Apache-2.0. Its source is not bundled.
The uniform tail comparison follows He, Tkocz and Wyczesany (arXiv:2305.06235).
See the module comments for mathematical attributions. The original Lean sources
are covered by the repository’s [MIT License](../LICENSE).
