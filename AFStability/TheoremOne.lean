import AFStability.GraphCanonicalComparison

/-! Theorem 1 of the stability article. The declarations below expose the
single-block graph construction, the selected replacement estimate, and
Proposition 1.1 separately before invoking the several-block induction. -/
noncomputable section
namespace AFStability
open AFPart2.Geometry OneBlock

/-- The measured networks for the positive intrinsic atoms of each selected
polytopal replacement, with uniform constants and the actual mixed-volume law. -/
theorem oneBlockNetworks : OneBlockNetworkExistence := by
  intro k d C a hc center poly e ξ src
  exact realization_of_canonical_fans hc a poly e ξ _ (canonicalFanExistence k d C a hc center poly e ξ src)

/-- The form of the graph and energy estimates of Lemma 1.7 used in Lemma 1.8. -/
theorem oneBlockCharts : OneBlockChartExistence := by
  intro k d C a e ξ hc center poly src
  exact atlas_of_realized_networks hc a poly e ξ src (oneBlockNetworks k d C a hc center poly e ξ src)

/-- Lemma 1.8, the uniform selection estimate when the outside bodies are polytopes. -/
theorem lemmaOneEight : PolytopalOutsideSelection := by
  intro k d C a e ξ hc center poly src
  exact lemmaOneEight_of_atlas hc a poly e ξ src (oneBlockCharts k d C a e ξ hc center poly src).some

/-- Proposition 1.1. At most one maximal critical set contains a nonpolytopal body. -/
theorem propositionOneOne {k : ℕ} (C : Refs k) (hc : Critical C)
    (one : (exceptional C).card ≤ 1) : Stable C := by
  rcases Nat.eq_zero_or_pos (exceptional C).card with zero | pos
  · exact stable_of_zero_exceptional C hc zero
  · apply (stable_recentered C).mpr
    apply centered_one_block_of_selection lemmaOneEight _ ((critical_recentered C).mp hc) (centered_recentered C)
    rw [← exceptional_recentered C]
    omega

/-- Theorem 1. For each critical tuple there is one stability constant.
After a primitive virtual body is fixed, the same translation and family of
degenerate functions work for every convex test body contained in the unit ball. -/
theorem theoremOne : TheoremOne :=
  theoremOne_of_one_block fun _ C hc one => propositionOneOne C hc one.le

end AFStability
