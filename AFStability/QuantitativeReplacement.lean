import AFStability.QuantitativeApproximation
import AFStability.ApproximationLimit
import AFStability.PolytopeGeometryHalfspaces

/-! Equality Proposition 7.1 and stability Proposition 1.9, with explicit
remaining polyhedral and finite-trace geometry. The multiplicative constant
below depends on the prescribed tuple only through the lower volume floor. -/
noncomputable section
namespace AFStability.Quantitative
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages
variable {k : ℕ}

theorem sameBlocks_comp {A B C : Refs k} (h : sameBlocks A B) (h' : sameBlocks B C) : sameBlocks A C := by
  refine ⟨?_,?_,?_⟩
  · intro a
    obtain ⟨b,hb⟩ := h.1 a
    obtain ⟨c,hc⟩ := h'.1 b
    exact ⟨c,hc.trans hb⟩
  · intro c
    obtain ⟨b,hb⟩ := h'.2.1 c
    obtain ⟨a,ha⟩ := h.2.1 b
    exact ⟨a,ha.trans hb⟩
  · intro a i hi
    obtain ⟨b,hb⟩ := h.1 a
    exact (h.2.2 a i hi).trans (h'.2.2 b i (hb ▸ hi))

/-- The factor in stability Proposition 1.9. Its arguments are exactly the
ambient dimension, the enclosing radius and a positive lower volume floor. -/
def replacementFactor (k : ℕ) (M d : ℝ) :=
  let Z : Body (k+2) := (M+1) • ball _
  let U := Q (fun _ : Fin k => Z) (atom Z) (atom Z)
  (patchFactor d U (M+1))^k * Real.sqrt (k+2 : ℝ)

/-- The stability constant is O(1+K) with a completely explicit coefficient.
The approximants retain the polytopes in every maximal critical block.
The fixed finite trace space and existence of a single simplicial refinement
are separated from the stability estimate. -/
theorem uniform_replacements (P C : Refs k) (crit : Critical P) (poly : ∀ i, isPoly (P i))
    (center : centeredRefs P) (cover : Enlarges P C) {M d K : ℝ}
    (hm : 1 ≤ M) (hd : 0 < d) (floor : LowerFloor P d) (outside : ∀ i, C i ≤ M • ball _)
    (regular : RegularRefinements (k+2))
    (space : FixedBlockSpace C (PartI.area C (ball _)))
    (hK : 0 ≤ K) (base : HoldsWith P K) : HoldsWith C (replacementFactor k M d * (1+K)) := by
  obtain ⟨G⟩ := commonFanApproximation P C poly center cover hm outside regular
  let Z := (M+1) • ball (k+2)
  let U := Q (fun _ : Fin k => Z) (atom Z) (atom Z)
  let J := patchFactor d U (M+1)
  have hc := blocks_of_enlarges crit cover
  have hcj j := blocks_of_enlarges crit (G.cover j)
  have hn : 1 ≤ Real.sqrt (k+2 : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ k+2 by linarith [Nat.cast_nonneg (α:=ℝ) k])
    simpa using this
  have b := (correctionBound_of_holdsWith P base).mono
    (show K/Real.sqrt (k+2 : ℝ) ≤ K from div_le_self hK hn)
  apply holdsWith_of_uniform_approximants hc.1 space G.seq (fun j => (hcj j).1)
    (fun j => sameBlocks_comp (sameBlocks_reverse hc.2) (hcj j).2) G.convergence
  intro j
  have hfan i (hi : G.seq j i ≠ P i) := G.compatible j i hi
  have hstep := polytopal_replacements P (G.seq j) crit (G.cover j) center
    (by linarith : 1 ≤ M+1) hd floor (G.bounds j) (le_refl U)
    (fun i hi => ⟨(hfan i hi).1,(hfan i hi).2.1,⟨facetHalfspacesOfFullPolytope _ (hfan i hi).1.1 (hfan i hi).1.2.1⟩,(hfan i hi).2.2⟩) hK b
  have hb : CorrectionBound P (G.seq j) (J^k*(1+K)) := hstep.mono (by linarith)
  have hout := holdsWith_of_correctionBound (hcj j).2 hb
  convert hout using 1
  dsimp only [replacementFactor,J,U,Z]
  ring

/-- Equality Proposition 7.1 with the single constant chosen before the
moving tuple. The polytopal base can be supplied by equality Proposition 6.1. -/
theorem fixed_blocks_uniform (P : Refs k) (crit : Critical P) (poly : ∀ i, isPoly (P i))
    (center : centeredRefs P) {M : ℝ} (hm : 1 ≤ M)
    (regular : RegularRefinements (k+2))
    (traces : ∀ C : Refs k, Enlarges P C → Nonempty (FixedBlockSpace C (PartI.area C (ball _)))) :
    ∃ B ≥ (0 : ℝ), ∀ C : Refs k, Enlarges P C → (∀ i, C i ≤ M • ball _) → HoldsWith C B := by
  obtain ⟨R,hr,_,_,href⟩ := finiteRefinement regular P poly
  obtain ⟨K,hK,hs⟩ := stable_of_common_simple_refinement P crit poly R hr href
  obtain ⟨d,hd,hδ⟩ := lowerFloor_exists P crit
  let Z := (M+1) • ball (k+2)
  let U := Q (fun _ : Fin k => Z) (atom Z) (atom Z)
  have hU : 0 ≤ U := mul_nonneg (by positivity) (by simpa using PartI.nonnegative (fun _ : Fin k => Z) Z Z)
  have hc := (patch_constants_nonneg hd hU (show 0 ≤ M+1 by linarith)).2.2
  have pos : 0 ≤ replacementFactor k M d := by
    change 0 ≤ patchFactor d U (M+1)^k * Real.sqrt (k+2 : ℝ)
    positivity
  refine ⟨replacementFactor k M d * (1+K),mul_nonneg pos (by linarith),?_⟩
  intro C hC hout
  obtain ⟨S⟩ := traces C hC
  exact uniform_replacements P C crit poly center hC hm hd hδ hout regular S hK hs

end AFStability.Quantitative
