import AFStability.GraphFiniteWeights

/-! Uniform bounds for all genuine endpoints and for the subdivisions of
whole-line cells at their closest points. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Set
open scoped Pointwise
variable {n : ℕ} {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)

theorem uniform_face_vertices (W : Submodule ℝ (Space n)) :
    ∃ B ≥ (0:ℝ), ∀ (v : Dir n) (A : ∀ j, Finset (↥(P.nodes j))), (∀ j, (A j).Nonempty) →
      ∀ x ∈ (P.chartFace W v.val A).extremePoints ℝ, ‖x‖ ≤ B := by
  obtain ⟨B,hB,bnd⟩ := P.uniform_cell_vertices W
  refine ⟨B,hB,?_⟩
  intro v A hn x hx
  classical
  choose p hp using hn
  let singleton (j) : Finset (↥(P.nodes j)) := {p j}
  have sub : P.chartFace W v.val A ⊆ P.chartFace W v.val singleton :=
    fun _ h => ⟨h.1,fun j y hy => (Finset.mem_singleton.mp hy) ▸ h.2 j _ (hp j)⟩
  have face := P.chartFace_inter_isExtreme W v.val singleton A (fun j => Finset.singleton_nonempty _)
  rw [inter_eq_right.mpr sub] at face
  have ext := face.extremePoints_subset_extremePoints hx
  let z : W := ⟨x,(extremePoints_subset hx).1⟩
  have mapCell (w : W) : w ∈ P.cell W v.val p ↔ w.val ∈ P.chartFace W v.val singleton := by
    change (∀ j, _) ↔ w.val ∈ W ∧ ∀ j, ∀ b ∈ singleton j, _
    simp [singleton,w.property]
  apply bnd v p z
  apply mem_extremePoints_iff_left.mpr
  refine ⟨(mapCell z).mpr (extremePoints_subset ext),?_⟩
  rintro y hy w hw ⟨s,t,hs,ht,hst,he⟩
  apply Subtype.ext
  exact (mem_extremePoints_iff_left.mp ext).2 _ ((mapCell y).mp hy) _ ((mapCell w).mp hw)
    ⟨s,t,hs,ht,hst,congrArg Subtype.val he⟩

/-- The closest point in the affine hull of each chart face is uniformly
bounded. The quadratic estimate uses fixed projected vertex differences,
so changing the unit intrinsic direction changes only its bounded offsets. -/
theorem uniform_face_anchors (W : Submodule ℝ (Space n)) :
    ∃ B ≥ (0:ℝ), ∀ (v : Dir n) (A : ∀ j, Finset (↥(P.nodes j))), ∀ x ∈ P.chartFace W v.val A,
      x ∈ (P.faceDirection W A)ᗮ → ‖x‖ ≤ B := by
  classical
  let L := (j : J) → Finset (↥(P.nodes j))
  have byLabel (A : L) : ∃ K ≥ (0:ℝ), ∀ (v : Dir n) x, x ∈ P.chartFace W v.val A →
      x ∈ (P.faceDirection W A)ᗮ → ‖x‖ ≤ K := by
    let Z := W ⊓ (P.faceDirection W A)ᗮ
    let B := P.pairRows A
    let q (x : Z) := ∑ r ∈ B, inner ℝ r x.val ^ 2
    have cont : Continuous q := by unfold q; fun_prop
    have scale (t : ℝ) (x : Z) : q (t•x) = t^2*q x := by
      simp only [q,Submodule.coe_smul_of_tower,real_inner_smul_right,mul_pow,Finset.mul_sum]
    have positive (x : Z) (hx : x ≠ 0) : 0 < q x := by
      by_contra! hle
      have hzero := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have vanish : ∀ r ∈ B, inner ℝ r x.val = 0 := fun r hr => sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero r hr)
      have ker : Submodule.span ℝ (B : Set (Space n)) ≤ (innerSL ℝ x.val).toLinearMap.ker := by
        apply Submodule.span_le.mpr
        intro r hr
        change inner ℝ x.val r = 0
        rw [real_inner_comm]; exact vanish r hr
      have inD : x.val ∈ P.faceDirection W A :=
        ⟨x.property.1,(Submodule.mem_orthogonal' _ _).mpr (fun r hr => ker hr)⟩
      have hself := ((P.faceDirection W A).mem_orthogonal _).mp x.property.2 _ inD
      exact hx (Subtype.ext (inner_self_eq_zero.mp hself))
    obtain ⟨K,hK,hsq⟩ := AFPart2.Stability.norm_sq_le_energy q cont scale positive
    let M := ∑ r ∈ B, ‖r‖^2
    have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    refine ⟨Real.sqrt (K*M),Real.sqrt_nonneg _,?_⟩
    intro v x hx hxper
    let z : Z := ⟨x,hx.1,hxper⟩
    have hbound : q z ≤ M := by
      apply Finset.sum_le_sum
      intro r hr
      have hb := hr
      change r ∈ P.pairRows A at hb
      simp only [pairRows,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image] at hb
      obtain ⟨j,p,hp,s,hs,he⟩ := hb
      have hz : inner ℝ r (v.val+x) = 0 := by rw [←he,inner_sub_left,hx.2 j p hp,hx.2 j s hs,sub_self]
      rw [inner_add_right] at hz
      have eq : inner ℝ r z.val = -inner ℝ r v.val := by change inner ℝ r x = _; linarith
      rw [eq,neg_sq,← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      have hle := real_inner_le_norm r v.val
      have hge := real_inner_le_norm (-r) v.val
      exact abs_le.mpr ⟨by simpa using (neg_le_neg hge),by simpa using hle⟩
    exact (Real.le_sqrt (norm_nonneg x) (mul_nonneg hK.le hM)).mpr
      ((hsq z).trans (mul_le_mul_of_nonneg_left hbound hK.le))
  choose K hn hK using byLabel
  refine ⟨∑ A : L, K A,Finset.sum_nonneg (fun i _ => hn i),?_⟩
  intro v A x hx hp
  exact (hK A v x hx hp).trans (Finset.single_le_sum (f:=K) (fun i _ => hn i) (Finset.mem_univ A))

end AFStability.Graph.PolytopeVertices
