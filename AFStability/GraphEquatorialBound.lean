import AFStability.GraphEquatorialReference

/-! Transfer of the equatorial trace estimate and control of the positive
sum of all transverse chart energies in Lemmas 1.7 and 1.8. -/
noncomputable section
namespace AFStability.Graph.EquatorialSubdivision
open AFPart2 AFPart2.Geometry MeasureTheory Set
variable {k d : ℕ} {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
variable (H : EquatorialSubdivision C a e)

/-- Pointwise version for a list of weight tests chosen before either
quadrature measure. The two equalities come from the same application of
`matching` or by transitivity through the original measure. -/
theorem controlled_split_of_matching (A A₁ : Body d) (T : Refs k) {J : Type*} [Fintype J]
    (B : Directions (k+2) J) (real : ((H.directions A).append B).PolyhedralRefinements T)
    (hp : ∀ i, 0 ≤ B.weight i)
    (off : ∀ i, B.weight i ≠ 0 → ∀ s ∈ Ioo 0 (B.len i), B.unitArc i s ∉ sphericalEquator (blockSpace C a.val))
    (z : Virtual (k+2)) (positive : 0 ≤ B.transverseEnergy z)
    (measure : H.arclength A = H.arclength A₁) (energy : H.angularEnergy A z = H.angularEnergy A₁ z)
    {K : ℝ} (hK : 0 ≤ K) (ref : 0 ≤ H.angularEnergy A₁ z ∧
      absIntegral (H.area A₁) (virtualTrace _ z) ≤ K * Real.sqrt (H.angularEnergy A₁ z)) :
    absIntegral ((PartI.area T (ball _)).restrict (sphericalEquator (blockSpace C a.val))) (virtualTrace _ z) ≤
      (K*Real.sqrt (k+2:ℝ)) * Real.sqrt (-form T z z) ∧
    B.transverseEnergy z ≤ (k+2:ℝ) * (-form T z z) := by
  have eq : H.area A = H.area A₁ := FiniteMeasure.toMeasure_injective measure
  have en := H.energy_of_refinements A T B real z
  change _ = _ + B.transverseEnergy z at en
  rw [energy] at en
  have total : H.angularEnergy A₁ z + B.transverseEnergy z = (k+2:ℝ)*(-form T z z) := by linarith only [en]
  have low : 0 ≤ H.angularEnergy A₁ z := ref.1
  have ord : H.angularEnergy A₁ z ≤ (k+2:ℝ)*(-form T z z) := total ▸ le_add_of_nonneg_right positive
  refine ⟨?_,total ▸ le_add_of_nonneg_left low⟩
  rw [H.restrict_area_of_refinements A T B real hp off,eq]
  calc
    _ ≤ K*Real.sqrt (H.angularEnergy A₁ z) := ref.2
    _ ≤ K*Real.sqrt ((k+2:ℝ)*(-form T z z)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ord) hK
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ (k+2:ℝ)),mul_assoc]

/-- One finite set of intrinsic moments works simultaneously for the
actual restricted mixed area of every replacement and the sum of all its
nonnegative transverse chart terms. The reference estimate on the chosen
trace space is produced by `reference_control`. -/
theorem controlled_split (hc : Critical C) (A₁ : Body d) (full₁ : direction A₁ = ⊤)
    (ξ₁ : Area d) (surf₁ : IsSurfaceArea A₁ ξ₁)
    (P : Virtual (k+2) → Prop) {K : ℝ} (hK : 0 ≤ K)
    (reference : ∀ z, P z → 0 ≤ H.angularEnergy A₁ z ∧
      absIntegral (H.area A₁) (virtualTrace _ z) ≤ K * Real.sqrt (H.angularEnergy A₁ z)) :
    ∃ (m : ℕ) (g : Fin m → C(Dir d,ℝ)), ∀ (A : Body d), direction A = ⊤ → ∀ ξ : Area d,
      IsSurfaceArea A ξ → (∀ j, moment ξ (g j) = moment ξ₁ (g j)) →
      ∀ (T : Refs k) (J : Type) [Fintype J] (B : Directions (k+2) J),
      ((H.directions A).append B).PolyhedralRefinements T → (∀ i, 0 ≤ B.weight i) →
      (∀ i, B.weight i ≠ 0 → ∀ s ∈ Ioo 0 (B.len i), B.unitArc i s ∉ sphericalEquator (blockSpace C a.val)) →
      ∀ z, P z → 0 ≤ B.transverseEnergy z →
        absIntegral ((PartI.area T (ball _)).restrict (sphericalEquator (blockSpace C a.val))) (virtualTrace _ z) ≤
          (K*Real.sqrt (k+2:ℝ)) * Real.sqrt (-form T z z) ∧
        B.transverseEnergy z ≤ (k+2:ℝ) * (-form T z z) := by
  obtain ⟨m,g,match'⟩ := H.matching hc
  refine ⟨m,g,?_⟩
  intro A hA ξ hξ same T J _ B real hp off z hz positive
  obtain ⟨measure,energy⟩ := match' A A₁ hA full₁ ξ ξ₁ hξ surf₁ same
  exact H.controlled_split_of_matching A A₁ T B real hp off z positive measure (energy z) hK (reference z hz)

end AFStability.Graph.EquatorialSubdivision
