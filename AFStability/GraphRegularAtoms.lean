import AFStability.GraphFaceMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Classical exposed-face measures at regular points of an arc.
The second exposed faces all lie in translates of a proper hyperplane
unless the direction of the second exposure is parallel to the arc. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Filter Set MeasureTheory
open scoped Pointwise
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- Every mixed finite difference vanishes if all listed sets are parallel
to translates of one proper linear hyperplane, even when some sets are empty. -/
theorem polarization_zero_parallel (T : List (Set F)) (w : F) (hw : w ≠ 0)
    (parallel : ∀ i : Fin T.length, ∀ x ∈ T.get i, ∀ y ∈ T.get i, inner ℝ (x-y) w = 0) :
    polarization volume T = 0 := by
  classical
  let W := (ℝ ∙ w)ᗮ
  have prop : W ≠ ⊤ := by
    intro h
    have H : w ∈ W := h ▸ Submodule.mem_top
    exact hw (inner_self_eq_zero.mp ((Submodule.mem_orthogonal_singleton_iff_inner_right.mp H)))
  have null (s : Finset (Fin T.length)) : volume (∑ i ∈ s, T.get i) = 0 := by
    rcases (∑ i ∈ s, T.get i).eq_empty_or_nonempty with h|⟨y,hy⟩
    · rw [h,measure_empty]
    have sub : ∑ i ∈ s, T.get i ⊆ (fun x => x+(-y)) ⁻¹' (W : Set F) := by
      intro x hx
      obtain ⟨p,hp,ehp⟩ := (Set.mem_finset_sum s T.get x).mp hx
      obtain ⟨q,hq,ehq⟩ := (Set.mem_finset_sum s T.get y).mp hy
      change x + -y ∈ (ℝ ∙ w)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,← sub_eq_add_neg,← ehp,← ehq,← Finset.sum_sub_distrib,sum_inner]
      exact Finset.sum_eq_zero fun i hi => parallel i _ (hp hi) _ (hq hi)
    exact measure_mono_null sub ((measure_preimage_add_right volume (-y) (W : Set F)).trans
      (Measure.addHaar_submodule volume W prop))
  unfold polarization
  simp only [null,ENNReal.toReal_zero,mul_zero,Finset.sum_const_zero,zero_div]

variable {n k : ℕ}

def secondPlane {u : Dir n} (b : TangentDir u) : Submodule ℝ (faceSpace u) := (ℝ ∙ b.val)ᗮ

def secondFace {u : Dir n} (Y : ConvexBody (faceSpace u)) (b : TangentDir u) :
    Set (secondPlane b) := (secondPlane b).orthogonalProjection ''
      {x | x ∈ Y.carrier ∧ inner ℝ x b.val = faceSupport Y b}

def secondFaceVolume (C : Refs k) (u : Dir (k+2)) (b : TangentDir u) : ℝ :=
  polarization volume (List.ofFn fun i => secondFace (projectedFace (C i) u) b)

/-- A form of the ordinary facet-atom identity in the intrinsic hyperplane,
with both successive exposed faces and orthogonal projections explicit. -/
def TangentAtomFormula (C : Refs k) (u : Dir (k+2)) (σ : Measure (TangentDir u)) : Prop :=
  ∀ b, σ.real {b} = secondFaceVolume C u b

/-- At a regular point of the original spherical arc the reference faces
have a common orthogonal direction a. All secondary face atoms outside its
axis vanish, measured in their own actual secondary tangent spaces. -/
theorem secondFaceVolume_zero (C : Refs k) (u : Dir (k+2)) (a b : TangentDir u)
    (transverse : a.val ∉ ℝ ∙ b.val)
    (parallel : ∀ i, ∀ x ∈ (projectedFace (C i) u).carrier,
      ∀ y ∈ (projectedFace (C i) u).carrier, inner ℝ (x-y) a.val = 0) :
    secondFaceVolume C u b = 0 := by
  letI : InnerProductSpace ℝ (secondPlane b) := (secondPlane b).innerProductSpace
  let W : Submodule ℝ (faceSpace u) := secondPlane b
  let w := W.orthogonalProjection a.val
  have hn : w ≠ 0 := by
    intro h
    have hh := Submodule.orthogonalProjection_eq_zero_iff.mp h
    exact transverse (by simpa [W,secondPlane] using hh)
  change polarization volume (List.ofFn fun i => secondFace (projectedFace (C i) u) b) = 0
  apply @polarization_zero_parallel (secondPlane b) _ (secondPlane b).innerProductSpace _ _ _ _ w hn
  intro i
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  rintro _ ⟨x,⟨hx,hxe⟩,rfl⟩ _ ⟨y,⟨hy,hye⟩,rfl⟩
  have hxy : x-y ∈ W := by
    change x-y ∈ (ℝ ∙ b.val)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_left]
    exact sub_eq_zero.mpr (hxe.trans hye.symm)
  let q : W := ⟨x-y,hxy⟩
  have hq : W.orthogonalProjection x - W.orthogonalProjection y = q := by
    rw [← map_sub]
    exact Submodule.orthogonalProjection_mem_subspace_eq_self q
  change inner ℝ (W.orthogonalProjection x - W.orthogonalProjection y) w = 0
  rw [hq,real_inner_comm]
  exact (W.inner_orthogonalProjection_eq_of_mem_right q a.val).trans
    ((real_inner_comm a.val q.val).symm.trans (parallel _ x hx y hy))

end AFStability.Graph
