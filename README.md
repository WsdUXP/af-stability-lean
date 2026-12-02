# Alexandrov–Fenchel stability in Lean 4

This repository proves Theorem 1 for arbitrary critical tuples of compact convex bodies. The entry point is `AFStability.theoremOne`, with mathematical statement `AFStability.TheoremOne`. The two Lake dependencies are mathlib and the mixed-volume library, pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean CheckStability.lean
lake env lean AuditTheoremOne.lean
```

[English proof guide](AF_Stability_Lean_Guide_English.pdf) · [中文证明说明](AF_Stability_Lean_Guide_Chinese.pdf) · [Assumptions and proofs](ASSUMPTIONS_AND_PROOFS.md)

The original `AFStability.*` import paths continue to work. Imports for geometry results forward to the corresponding `AFGeometry.*` module in the mixed-volume library.

[Complete index of the theorem proofs used by Theorem 1](docs/proof-dependencies.tsv)
