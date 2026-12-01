import AFStability.GraphMarkedCoordinates
import AFStability.GraphMarkedWeights
import AFStability.GraphEquatorialDirections
import AFStability.GraphArcEquatorCuts

/-! The canonical equatorial intervals satisfy the actual face-weight and
spherical interior-uniqueness requirements of the marked-fan construction. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n k d : ℕ}

namespace CircleFrame
variable {P : Submodule ℝ (Space n)} (F : CircleFrame P)

theorem spherical_injective_open {s t : ℝ} (hs : s ∈ Ioo (-(Real.pi/2)) (Real.pi/2))
    (ht : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) (eq : F.spherical s=F.spherical t) : s=t := by
  rw [F.spherical_eq_dir hs,F.spherical_eq_dir ht] at eq
  have he := congrArg (fun w : Dir n => inner ℝ F.q w.val / inner ℝ F.p w.val) eq
  dsimp only at he
  rw [F.parameter,F.parameter] at he
  exact Real.strictMonoOn_tan.injOn (by simpa [neg_div] using hs) (by simpa [neg_div] using ht) he

theorem positive_coordinate {s : ℝ} (hs : s ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    0 < inner ℝ F.p (F.spherical s).val := by
  change 0 < inner ℝ F.p (circle F.p F.q s)
  simpa [circle,inner_add_right,real_inner_smul_right,F.unitP,F.orth] using (Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using hs))

theorem equal_intervals {J : Type*} [Fintype J] {T : J → Body n} (V : PolytopeVertices T)
    (U : Finset (Dir n)) {s t : ℝ × ℝ} (hs : s ∈ F.angularIntervals V U) (ht : t ∈ F.angularIntervals V U)
    {r : ℝ} (a : r ∈ Ioo s.1 s.2) (b : r ∈ Ioo t.1 t.2) : s=t := by
  obtain ⟨sm,_,gap₁⟩ := Finset.mem_filter.mp hs
  obtain ⟨tm,_,gap₂⟩ := Finset.mem_filter.mp ht
  obtain ⟨sl,sr⟩ := Finset.mem_product.mp sm
  obtain ⟨tl,tr⟩ := Finset.mem_product.mp tm
  apply Prod.ext
  · exact le_antisymm (le_of_not_gt (fun h => gap₂ _ sl ⟨h,a.1.trans b.2⟩))
      (le_of_not_gt (fun h => gap₁ _ tl ⟨h,b.1.trans a.2⟩))
  · exact le_antisymm (le_of_not_gt (fun h => gap₁ _ tr ⟨a.1.trans b.2,h⟩))
      (le_of_not_gt (fun h => gap₂ _ sr ⟨b.1.trans a.2,h⟩))

end CircleFrame

namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)

theorem directions_plane (A : Body d) (i : H.Edge) :
    arcPlane ((H.directions A).sourceDir i) ((H.directions A).sourceTangent i)=i.1.val := by
  let F := H.frame i.1 i.2.1
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (F.spherical_mem (H.left i))
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (i.1.val.add_mem (i.1.val.smul_mem _ F.hp) (i.1.val.smul_mem _ F.hq))
  · rw [arcPlane_rank,H.rank _ i.1.property]

theorem directions_faceWeight (A : Body d) (i : H.Edge) (t : ℝ) (ht : t ∈ Ioo 0 ((H.directions A).len i)) :
    (H.directions A).faceWeight (intrinsicReplacement C a e A) i t=(H.directions A).weight i := by
  let s := t+H.left i
  have b : t < H.right i-H.left i := ht.2
  have hs : s ∈ Ioo (H.left i) (H.right i) := ⟨by dsimp [s];linarith [ht.1],by dsimp [s];linarith⟩
  let m := H.midpoint i
  have bodies : (fun j => exposedBody (intrinsicReplacement C a e A j) (H.arcp i s)) =
      (fun j => exposedBody (intrinsicReplacement C a e A j) (H.arcp i m)) := by
    funext j
    by_cases hj : j ∈ a.val
    · simp only [intrinsicReplacement,if_pos hj]
      rw [exposedBody_of_orthogonal _ _ (embeddedBody_inside e A) _ (H.arc_mem_equator i s),
        exposedBody_of_orthogonal _ _ (embeddedBody_inside e A) _ (H.arc_mem_equator i m)]
    · simp only [intrinsicReplacement,if_neg hj]
      exact (H.frame i.1 i.2.1).exposed_constant H.vertices H.marks i.2.2.property _ _ hs
        (H.midpoint_inside i) (⟨j,hj⟩ : Outside a.val)
  rw [Directions.faceWeight,H.directions_plane,H.directions_arc]
  change projectedEdgeVolume i.1.val (fun j => exposedBody (intrinsicReplacement C a e A j) (H.arcp i s)) =
    (k+1:ℝ)*(projectedEdgeVolume i.1.val (fun j => exposedBody (intrinsicReplacement C a e A j) (H.arcp i m))/(k+1:ℝ))
  rw [bodies];field_simp

private theorem angular_bounds (i : H.Edge) {s : ℝ} (h : s ∈ Ioo (H.left i) (H.right i)) :
    s ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
  let F := H.frame i.1 i.2.1
  obtain ⟨l,r⟩ := Finset.mem_product.mp (Finset.mem_filter.mp i.2.2.property).1
  exact ⟨(F.cuts_bounded _ _ _ l).1.trans_lt h.1,h.2.trans_le (F.cuts_bounded _ _ _ r).2⟩

private theorem indices_of_same_plane (i j : H.Edge) (plane : i.1=j.1) {s t : ℝ}
    (hs : s ∈ Ioo (H.left i) (H.right i)) (ht : t ∈ Ioo (H.left j) (H.right j))
    (same : H.arcp i s = H.arcp j t) : i=j := by
  obtain ⟨P,b,z⟩ := i
  obtain ⟨Q,c,y⟩ := j
  change P=Q at plane
  subst Q
  have sb := H.angular_bounds ⟨P,b,z⟩ hs
  have tb := H.angular_bounds ⟨P,c,y⟩ ht
  have bs : b=c := by
    have l := (H.frame P b).positive_coordinate sb
    have r := (H.frame P c).positive_coordinate tb
    change (H.frame P b).spherical s=(H.frame P c).spherical t at same
    rw [same] at l
    cases b <;> cases c <;> try rfl
    all_goals simp only [frame,Bool.false_eq_true,if_false,if_true,CircleFrame.reverse,inner_neg_left] at l r; linarith
  subst c
  have e := (H.frame P b).spherical_injective_open sb tb same
  subst t
  have eq := (H.frame P b).equal_intervals H.vertices H.marks z.property y.property hs ht
  obtain rfl : z=y := Subtype.ext eq
  rfl

theorem directions_disjointInteriors (A : Body d) : (H.directions A).disjointInteriors := by
  let B := H.directions A
  intro i j x y ne xi yi xj yj
  obtain ⟨s,hs,sx⟩ := (B.mem_openCone_iff_parameter i (H.directions_short A i) x).mp xi
  obtain ⟨t,ht,ty⟩ := (B.mem_openCone_iff_parameter i (H.directions_short A i) y).mp yi
  obtain ⟨r,hr,rx⟩ := (B.mem_openCone_iff_parameter j (H.directions_short A j) x).mp xj
  obtain ⟨z,hz,zy⟩ := (B.mem_openCone_iff_parameter j (H.directions_short A j) y).mp yj
  have inplane (h : H.Edge) (l : ℝ) : (B.unitArc h l).val ∈ h.1.val :=
    (H.directions_arc A h l).symm ▸ (H.frame h.1 h.2.1).spherical_mem _
  have ps : B.arc i s ∈ j.1.val := by change (B.unitArc i s).val ∈ j.1.val; rw [sx,←rx];exact inplane j r
  have pt : B.arc i t ∈ j.1.val := by change (B.unitArc i t).val ∈ j.1.val; rw [ty,←zy];exact inplane j z
  have st : s ≠ t := fun h => ne (sx.symm.trans ((congrArg (B.unitArc i) h).trans ty))
  have all : ∀ l, B.arc i l ∈ j.1.val := by
    rcases lt_or_gt_of_ne st with lt|lt
    · exact circle_contained_of_two_points _ _ _ hs.1 lt (ht.2.trans (H.directions_short A i)) ps pt
    · exact circle_contained_of_two_points _ _ _ ht.1 lt (hs.2.trans (H.directions_short A i)) pt ps
  have eq : i.1=j.1 := by
    apply Subtype.ext
    apply Submodule.eq_of_le_of_finrank_le
    · rw [←H.directions_plane A i]
      apply sup_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (by simpa [Directions.arc,circle] using all 0)
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (by simpa [Directions.arc,circle] using all (Real.pi/2))
    · rw [H.rank _ i.1.property,H.rank _ j.1.property]
  have bounds (h : H.Edge) (l : ℝ) (hl : l ∈ Ioo 0 (B.len h)) : l+H.left h ∈ Ioo (H.left h) (H.right h) := by
    change l ∈ Ioo 0 (H.right h-H.left h) at hl
    constructor <;> linarith [hl.1,hl.2]
  exact H.indices_of_same_plane i j eq (bounds i s hs) (bounds j r hr)
    ((H.directions_arc A i s).symm.trans ((sx.trans rx.symm).trans (H.directions_arc A j r)))

end EquatorialSubdivision
end AFStability.Graph
