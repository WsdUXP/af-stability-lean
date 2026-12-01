import AFStability.GraphTraceEstimate
import AFStability.OneBlockEstimate
import AFStability.QuadratureSphere

/-! The finite replacement and one-block estimates of Lemma 1.8, conditional
on the positive-face graph realization and the classical mixed area identities. -/
noncomputable section
open Set MeasureTheory Topology
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFPart2.Stability AFStability.Quadrature
variable {k d : ℕ}

theorem zeroTrace_of_measuredCharts {C : Refs k} (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (H : DualityFamily C a (ball _) e)
    (minkowski : SurfaceAreaExistence d) (z : Virtual (k+2))
    (prim : ∀ A, direction A = ⊤ → form (intrinsicReplacement C a e A) z (atom (ball _)) = 0)
    {c : ChartConstants} {δ : ℝ} (hδ : 0 ≤ δ)
    (charts : MeasuredCharts c (blockSpace C a.val) H.S z δ) :
    ∃ s ∈ blockSpace C a.val, absIntegral H.S (virtualTrace _ (z-atom (pointBody s))) ≤
      (2*c.bound)*Real.sqrt δ := by
  obtain ⟨χ,hχ,hclose⟩ := charts.estimate hδ
  obtain ⟨s,hs,hh⟩ := intrinsic_cancellation a _ H minkowski z 0 χ hχ
    (by intro A hA; simp [prim A hA])
  refine ⟨s,hs,?_⟩
  have he : absIntegral H.S (virtualTrace _ (z-atom (pointBody s))) ≤
      2*absIntegral H.S (virtualTrace _ (z-χ)) := by
    simpa [absIntegral,virtualTrace,eval_atom,supportFn_pointBody] using hh
  exact he.trans ((mul_le_mul_of_nonneg_left hclose (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- The area measures eligible for the one-block estimate: equal mass,
first and second moments, and a fixed finite set of equatorial edge weights. -/
def Eligible (ξ : Area d) {p : ℕ} (fixed : Fin p → C(Dir d,ℝ)) (ν : Area d) : Prop :=
  (ν : Measure (Dir d)).support.Finite ∧ ν.mass = ξ.mass ∧
  (∫ u, sphereMoments d u ∂(ν : Measure (Dir d))) = ∫ u, sphereMoments d u ∂(ξ : Measure (Dir d)) ∧
  ∀ i, (∫ u, fixed i u ∂(ν : Measure (Dir d))) = ∫ u, fixed i u ∂(ξ : Measure (Dir d))

/-- Selection with every requested extra moment. The geometric inputs on the
graph side are an actual measured chart atlas at each zero-trace function and
the intrinsic replacement/pairing data for classical duality. -/
theorem criticalPolytopes_of_measuredCharts [Nonempty (Dir d)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ξ : Area d) {p : ℕ} (fixed : Fin p → C(Dir d,ℝ)) (T : Area d → Refs k)
    (μ : Area d → Area (k+2)) (P W : Submodule ℝ (Virtual (k+2))) (R : Virtual (k+2) →ₗ[ℝ] F)
    (hWP : W ≤ P) (c : ChartConstants) (minkowski : SurfaceAreaExistence d)
    (D : P → C(Dir d,ℝ))
    (sampleNonneg : ∀ (r : MomentRule (sphereMoments d) (∫ u, sphereMoments d u ∂(ξ.normalize : Measure _))) (z : P),
      0 ≤ ∫ u, D z u ∂(ruleMeasure ξ.mass r.val : Measure (Dir d)))
    (sampleTrace : ∀ r : MomentRule (sphereMoments d) (∫ u, sphereMoments d u ∂(ξ.normalize : Measure _)),
      ∃ l : ℕ, ∀ z : P, (traceDistance R W z.val)^2 ≤ l * ∫ u, D z u ∂(ruleMeasure ξ.mass r.val : Measure (Dir d)))
    (density : ∀ ν, Eligible ξ fixed ν → ∀ z : P,
      (∫ u, D z u ∂(ν : Measure (Dir d))) = -form (T ν) z.val z.val)
    (rad : ∀ ν, Eligible ξ fixed ν → ∀ w ∈ W, inRadical (form (T ν)) w)
    (primitive : ∀ ν, Eligible ξ fixed ν → ∀ z ∈ P, form (T ν) z z ≤ 0)
    (bounds : ∀ x y, ∃ M : ℝ, ∀ ν, Eligible ξ fixed ν → |form (T ν) x y| ≤ M)
    {M : ℝ} (hM : 0 ≤ M) (mass : ∀ ν, Eligible ξ fixed ν → (μ ν : Measure (Dir (k+2))).real univ ≤ M)
    (linear : ∀ s : Space (k+2), atom (pointBody s) ∈ W)
    (geometry : ∀ ν, Eligible ξ fixed ν → ∃ (a : MaxBlock (T ν)) (e : Space d ≃ₗᵢ[ℝ] blockSpace (T ν) a.val)
      (H : DualityFamily (T ν) a (ball _) e), H.S = μ ν ∧
        ∀ z ∈ P, R z = 0 →
          (∀ A, direction A = ⊤ → form (intrinsicReplacement (T ν) a e A) z (atom (ball _)) = 0) ∧
          Nonempty (MeasuredCharts c (blockSpace (T ν) a.val) H.S z (-form (T ν) z z))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (f : Fin m → C(Dir d,ℝ)),
      ∃ ν : Area d, Eligible ξ fixed ν ∧
        (∀ i, (∫ u, f i u ∂(ν : Measure (Dir d))) = ∫ u, f i u ∂(ξ : Measure (Dir d))) ∧
        ∀ g ∈ P, ∃ w ∈ W,
          absIntegral (μ ν) (virtualTrace _ (g-w)) ≤ K*Real.sqrt (-form (T ν) g g) := by
  classical
  obtain ⟨A,hA,hsel⟩ := finiteCriticalTraces ξ (sphereMoments d)
    (fun z : P => (traceDistance R W z.val)^2) D (fun _ => sq_nonneg _) sampleNonneg sampleTrace
  let S := {ν : Area d // Eligible ξ fixed ν ∧ ∀ z : P,
    (traceDistance R W z.val)^2 ≤ A * -form (T ν) z.val z.val}
  have zero (i : S) (z : Virtual (k+2)) (hz : z ∈ P) (hr : R z = 0) :
      ∃ w ∈ W, absIntegral (μ i.val) (virtualTrace _ (z-w)) ≤
        (2*c.bound)*Real.sqrt (-form (T i.val) z z) := by
    obtain ⟨a,e,H,hμ,more⟩ := geometry i.val i.property.1
    obtain ⟨prim,⟨charts⟩⟩ := more z hz hr
    obtain ⟨s,_,hs⟩ := zeroTrace_of_measuredCharts a e H minkowski z prim
      (neg_nonneg.mpr (primitive _ i.property.1 _ hz)) charts
    exact ⟨atom (pointBody s),linear s,hμ ▸ hs⟩
  obtain ⟨K,hK,hs⟩ := uniformPrimitiveEstimate P W R (fun i : S => form (T i.val))
    (fun i => μ i.val) hWP (fun i x y => form_symm _ _ _) (fun i => rad _ i.property.1)
    (fun i => primitive _ i.property.1) (fun x y => by
      obtain ⟨N,hN⟩ := bounds x y
      exact ⟨N,fun i => hN i.val i.property.1⟩) hA hM (mul_nonneg (by norm_num) c.bound_nonneg)
    (fun i => mass _ i.property.1) (fun i g hg => i.property.2 ⟨g,hg⟩) zero
  refine ⟨K,hK,fun m f => ?_⟩
  let both : Fin (p+m) → C(Dir d,ℝ) := Fin.addCases fixed f
  obtain ⟨ν,hf,hm,hη,htest,hT⟩ := hsel (p+m) both
  have good : Eligible ξ fixed ν :=
    ⟨hf,hm,hη,fun i => by simpa [both] using htest (Fin.castAdd m i)⟩
  let i : S := ⟨ν,good,fun z => density ν good z ▸ hT z⟩
  exact ⟨ν,good,fun j => by simpa [both] using htest (Fin.natAdd p j),hs i⟩

end AFStability.OneBlock
