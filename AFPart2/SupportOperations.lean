import AFPart2.Geometry

/-! Support planes of compact convex bodies and Minkowski operations. -/

open Set
open scoped Pointwise
noncomputable section

namespace AFPart2.Geometry

variable {n : ℕ}

/-- An exposed face in each direction is nonempty. -/
theorem exists_supportPoint (K : Body n) (u : Dir n) :
    ∃ x ∈ K.carrier, inner ℝ x (u : Space n) = supportFn K u := by
  have hc : Continuous (fun x : Space n => inner ℝ x (u : Space n)) :=
    continuous_id.inner continuous_const
  obtain ⟨x,hx,hmax⟩ := K.isCompact'.exists_isMaxOn K.nonempty' hc.continuousOn
  refine ⟨x,hx,?_⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨x,hx,rfl⟩, fun _ ⟨y,hy,e⟩ => e ▸ hmax hy⟩

theorem inner_le_supportFn (K : Body n) (u : Dir n) {x : Space n} (hx : x ∈ K.carrier) :
    inner ℝ x (u : Space n) ≤ supportFn K u := by
  have hc : Continuous (fun x : Space n => inner ℝ x (u : Space n)) :=
    continuous_id.inner continuous_const
  exact le_csSup (K.isCompact'.bddAbove_image hc.continuousOn) ⟨x,hx,rfl⟩

@[simp] theorem supportFn_zero : supportFn (0 : Body n) = 0 := by
  funext u
  change sSup ((fun x : Space n => inner ℝ x (u : Space n)) '' ((0 : Body n) : Set (Space n))) = 0
  simp [ConvexBody.coe_zero]

@[simp] theorem supportFn_add (K L : Body n) : supportFn (K+L) = supportFn K + supportFn L := by
  funext u
  change supportFn (K+L) u = supportFn K u + supportFn L u
  apply le_antisymm
  · obtain ⟨z,hz,he⟩ := exists_supportPoint (K+L) u
    obtain ⟨x,hx,y,hy,rfl⟩ := (show z ∈ K.carrier + L.carrier from hz)
    simpa [← he, inner_add_left] using add_le_add (inner_le_supportFn K u hx) (inner_le_supportFn L u hy)
  · obtain ⟨x,hx,he⟩ := exists_supportPoint K u
    obtain ⟨y,hy,hf⟩ := exists_supportPoint L u
    have hxy : x + y ∈ (K+L).carrier := ⟨x,hx,y,hy,rfl⟩
    simpa [inner_add_left,he,hf] using inner_le_supportFn (K+L) u hxy

/-- Positive homogeneity, including zero dilation. -/
theorem supportFn_pos_smul {t : ℝ} (ht : 0 ≤ t) (K : Body n) :
    supportFn (t • K) = t • supportFn K := by
  funext u
  change supportFn (t • K) u = t * supportFn K u
  apply le_antisymm
  · obtain ⟨z,hz,he⟩ := exists_supportPoint (t • K) u
    obtain ⟨x,hx,rfl⟩ := (show z ∈ t • K.carrier from hz)
    simpa [← he,real_inner_smul_left] using mul_le_mul_of_nonneg_left (inner_le_supportFn K u hx) ht
  · obtain ⟨x,hx,he⟩ := exists_supportPoint K u
    have htx : t • x ∈ (t • K).carrier := ⟨x,hx,rfl⟩
    simpa [real_inner_smul_left,he] using inner_le_supportFn (t • K) u htx

end AFPart2.Geometry
