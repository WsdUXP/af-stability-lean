# Theorem 1 — assumptions and proofs

The theorem `AFStability.theoremOne` proves L¹ stability for the Alexandrov–Fenchel inequality for every critical tuple of nonempty compact convex reference sets. The proof uses zero project axioms. Lean lists `propext`, `Classical.choice`, and `Quot.sound` as its axioms.

[English proof guide (PDF)](AF_Stability_Lean_Guide_English.pdf) · [中文证明指南 (PDF)](AF_Stability_Lean_Guide_Chinese.pdf)

## Hypotheses of the estimate

Fix an ambient dimension $n\ge 2$ and $n-2$ references $C_i$. Assume that each nonempty subtuple indexed by $J$ spans a direction space of dimension at least $|J|+1$. The virtual support function $f$ satisfies $V_n(f,B,\mathcal C)=0$, where $B$ denotes the unit ball. The estimate holds simultaneously for all nonempty compact convex test sets $X\subseteq B$. The constant depends only on the reference tuple. The translation and one degenerate term per maximal critical block may depend on $f$.

## Geometric inputs proved in Lean

| Declaration | Result |
| --- | --- |
| `AFStability.weighted_body_volume_polynomial` | Volume polynomial for weighted Minkowski sums of compact convex bodies. |
| `MixedVolume.existsUnique_mixedAreaMeasure` | Existence and uniqueness of mixed area measures in every positive dimension. |
| `MixedVolume.continuous_mixedAreaMeasure` | Joint weak continuity in the Hausdorff topology. |
| `AFStability.PartI.polyhedral_area` | For $n\ge 2$, finite support for polytopal arguments and the intrinsic mixed-volume formula for each atom. |
| `MixedVolume.isMixedAreaMeasure_line` | In dimension one the measure is $\delta_{-1}+\delta_{+1}$. |
| `AFStability.PartI.body_AF` | Alexandrov–Fenchel inequality. |
| `AFStability.PartI.polytopal_equality` | Classification of the radical on the maximal mixed-area support for every critical tuple of polytopes. |
| `AFStability.theoremOne` | Stability for all critical tuples, including lower-dimensional and nonpolytopal references. |

The geometry repository `mixed-volume-lean` proves the polytopal equality theorem in the module `AFGeometry.PolytopalEquality` and depends on mathlib. To use the full geometry library, write `import AFGeometry`. The stability repository imports the pinned geometry package.

## Reproducing the checks

In `mixed-volume-lean`, run

```sh
lake build
lake env lean Audit.lean
```

In `af-stability-lean`, run

```sh
lake build
lake env lean CheckStability.lean
lake env lean AuditTheoremOne.lean
```

The final command traverses the proof of Theorem 1, including its project dependencies, and checks its foundational axioms.
