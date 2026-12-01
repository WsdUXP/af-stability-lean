import AFStability.GraphEdgeAtoms

/-! Ordinary polytopal atom masses determine the full intrinsic area
measure at a vertex. The hypotheses here only compare scalar face volumes
with the incidence and weights of the finite outgoing arcs. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Filter Set MeasureTheory
open scoped Classical
variable {k n : ℕ}

private theorem finite_measure_eq_weights {S I : Type*} [TopologicalSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [DecidableEq S] [SecondCountableTopology S] [Fintype I]
    (μ : FiniteMeasure S) (finite : (μ : Measure S).support.Finite) (loc : I → S) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (atoms : ∀ x, (μ : Measure S).real {x} =
      ∑ i, if loc i = x then w i else 0) :
    (μ : Measure S) = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (loc i) := by
  classical
  let p := finite.toFinset ∪ Finset.univ.image loc
  have hp (i : I) : loc i ∈ p :=
    Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hm : ∀ᵐ x ∂(μ : Measure S), id x ∈ p := by
    filter_upwards [Measure.support_mem_ae (μ := (μ : Measure S))] with x hx
    exact Finset.mem_union.mpr (.inl (finite.mem_toFinset.mpr hx))
  have dec := (Measure.ae_mem_finset_iff_map_eq_sum_dirac (μ := (μ : Measure S)) (f := id) (s := p) aemeasurable_id).mp hm
  simp only [Measure.map_id,preimage_id_eq,id_eq] at dec
  have mass (x : S) : (μ : Measure S) {x} = ∑ i, if loc i = x then ENNReal.ofReal (w i) else 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure S) {x}),← measureReal_def,atoms,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> first | exact hn i | exact le_rfl)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : loc i = x <;> simp only [h,if_true,if_false,ENNReal.ofReal_zero]
  rw [dec]
  simp_rw [mass,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (loc i)]
  · simp
  · intro x _ hne
    simp [hne.symm]
  · exact fun h => False.elim (h (hp _))

/-- The vertex-local representation required by a SphericalFan follows
from the ordinary polytopal atom law, plus a list of outgoing directions
whose weights match the actual exposed-face volumes in the common
codimension-two ambient subspace. -/
theorem tangentArea_of_projected_edges {I : Type*} [Fintype I] (C : Refs k) (u : Dir (k+2))
    (σ : FiniteMeasure (TangentDir u)) (area : TangentAreaRep C u σ)
    (finite : (σ : Measure (TangentDir u)).support.Finite) (atoms : TangentAtomFormula C u σ)
    (loc : I → TangentDir u) (w : I → ℝ) (hn : ∀ i, 0 ≤ w i)
    (incidence : ∀ a, projectedEdgeVolume (arcPlane u a)
      (fun i => exposedBody (exposedBody (C i) u) (ambientTangent a)) =
        ∑ i, if loc i = a then w i else 0) :
    TangentAreaRep C u (∑ i, ENNReal.ofReal (w i) • Measure.dirac (loc i)) := by
  have H := finite_measure_eq_weights σ finite loc w hn fun a =>
    (atoms a).trans ((secondFaceVolume_eq_projectedEdgeVolume C u a).trans (incidence a))
  rwa [← H]

def oppositeTangent {u : Dir n} (a : TangentDir u) : TangentDir u :=
  ⟨-a.val,by simp⟩

private theorem antipodes_ne {u : Dir n} (a : TangentDir u) : oppositeTangent a ≠ a := by
  intro h
  have H := congrArg (fun x : TangentDir u => inner ℝ x.val a.val) h
  simp [oppositeTangent] at H
  nlinarith [sq_nonneg ‖a.val.val‖]

private theorem antipodes_of_span {u : Dir n} {a b : TangentDir u} (h : a.val ∈ ℝ ∙ b.val) :
    b = a ∨ b = oppositeTangent a := by
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
  have ht1 := congrArg norm ht
  simp only [norm_smul,Real.norm_eq_abs] at ht1
  have ha : ‖a.val‖ = 1 := by simp
  have hb : ‖b.val‖ = 1 := by simp
  rw [ha,hb,mul_one] at ht1
  rcases le_or_gt 0 t with hp|hm
  · rw [abs_of_nonneg hp] at ht1
    rw [ht1,one_smul] at ht
    exact .inl (Subtype.ext ht)
  · rw [abs_of_neg hm] at ht1
    have H : t = -1 := by linarith
    rw [H,neg_one_smul] at ht
    exact .inr (Subtype.ext (by simpa [oppositeTangent] using congrArg Neg.neg ht))

/-- The area measure at any regular point of the coarse spherical edge
consists of the two opposite tangents with equal, actual mixed-face mass. -/
theorem tangentArea_regular (C : Refs k) (u : Dir (k+2)) (a : TangentDir u)
    (σ : FiniteMeasure (TangentDir u)) (area : TangentAreaRep C u σ)
    (finite : (σ : Measure (TangentDir u)).support.Finite) (atoms : TangentAtomFormula C u σ)
    (parallel : ∀ i, ∀ x ∈ (exposedBody (C i) u).carrier, ∀ y ∈ (exposedBody (C i) u).carrier,
      inner ℝ (x-y) a.val.val = 0) :
    let w := projectedEdgeVolume (arcPlane u a) (fun i => exposedBody (C i) u)
    TangentAreaRep C u (ENNReal.ofReal w • Measure.dirac a + ENNReal.ofReal w • Measure.dirac (oppositeTangent a)) := by
  classical
  let w := projectedEdgeVolume (arcPlane u a) (fun i => exposedBody (C i) u)
  have wpos : (σ : Measure _).real {a} = w := (atoms a).trans (secondFaceVolume_regular C u a parallel)
  have wn : 0 ≤ w := wpos ▸ measureReal_nonneg
  have back (i : Fin k) (x) (hx : x ∈ (exposedBody (C i) u).carrier) (y) (hy : y ∈ (exposedBody (C i) u).carrier) :
      inner ℝ (x-y) (oppositeTangent a).val.val = 0 := by simpa [oppositeTangent] using parallel i x hx y hy
  have samePlane : arcPlane u (oppositeTangent a) = arcPlane u a := by
    change (ℝ ∙ u.val) ⊔ (ℝ ∙ (-a.val.val)) = (ℝ ∙ u.val) ⊔ (ℝ ∙ a.val.val)
    congr 1
    apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ (rfl : _ = _)
    · exact (ℝ ∙ a.val.val).neg_mem (Submodule.mem_span_singleton_self _)
    · simpa using (ℝ ∙ (-a.val.val)).neg_mem (Submodule.mem_span_singleton_self _)
  have wneg : (σ : Measure _).real {oppositeTangent a} = w := by
    rw [atoms,secondFaceVolume_regular C u _ back,samePlane]
  have proj (i : Fin k) : ∀ x ∈ (projectedFace (C i) u).carrier, ∀ y ∈ (projectedFace (C i) u).carrier,
      inner ℝ (x-y) a.val = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_sub]
    exact ((faceSpace u).inner_orthogonalProjection_eq_of_mem_right a.val (x-y)).trans (parallel i x hx y hy)
  let loc (b : Bool) := if b then a else oppositeTangent a
  have hmass (x : TangentDir u) : (σ : Measure _).real {x} =
      ∑ i : Bool, if loc i = x then w else 0 := by
    rcases eq_or_ne x a with rfl|ha
    · simp [loc,antipodes_ne,wpos]
    rcases eq_or_ne x (oppositeTangent a) with rfl|hb
    · simp [loc,(antipodes_ne a).symm,wneg]
    have hn : a.val ∉ ℝ ∙ x.val := fun H => (antipodes_of_span H).elim ha hb
    rw [atoms,secondFaceVolume_zero C u a x hn proj]
    simp [loc,ha.symm,hb.symm]
  have eq := finite_measure_eq_weights σ finite loc (fun _ => w) (fun _ => wn) hmass
  simp [loc] at eq
  change TangentAreaRep C u (ENNReal.ofReal w • Measure.dirac a + ENNReal.ofReal w • Measure.dirac (oppositeTangent a))
  rwa [← eq]

end AFStability.Graph
