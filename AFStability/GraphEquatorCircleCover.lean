import AFStability.GraphEquatorialDirections

/-! The closed candidate intervals on the two semicircles cover the whole
unit circle of each listed equatorial two-plane, including every cut. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {k n d : ℕ}

private theorem finite_adjacent_cover (B : Finset ℝ) {a b s : ℝ} (ha : a ∈ B) (hb : b ∈ B)
    (lt : a<b) (hs : s ∈ Icc a b) :
    ∃ l ∈ B, ∃ r ∈ B, l < r ∧ (∀ t ∈ B, t ∉ Ioo l r) ∧ s ∈ Icc l r := by
  classical
  by_cases low : s < b
  · let L := B.filter (· ≤ s)
    let R := B.filter (s < ·)
    have nl : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hs.1⟩⟩
    have nr : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,low⟩⟩
    let l := L.max' nl
    let r := R.min' nr
    have hl := Finset.mem_filter.mp (L.max'_mem nl)
    have hr := Finset.mem_filter.mp (R.min'_mem nr)
    refine ⟨l,hl.1,r,hr.1,hl.2.trans_lt hr.2,?_,hl.2,hr.2.le⟩
    intro t ht inside
    rcases le_or_gt t s with h|h
    · exact inside.1.not_ge (Finset.le_max' L t (Finset.mem_filter.mpr ⟨ht,h⟩))
    · exact inside.2.not_ge (Finset.min'_le R t (Finset.mem_filter.mpr ⟨ht,h⟩))
  · have eq := le_antisymm hs.2 (le_of_not_gt low)
    subst s
    let L := B.filter (· < b)
    have nl : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,lt⟩⟩
    let l := L.max' nl
    have hl := Finset.mem_filter.mp (L.max'_mem nl)
    exact ⟨l,hl.1,b,hb,hl.2,fun t ht inside => inside.1.not_ge (Finset.le_max' L t (Finset.mem_filter.mpr ⟨ht,inside.2⟩)),hl.2.le,le_rfl⟩

namespace CircleFrame
variable {P : Submodule ℝ (Space n)} (F : CircleFrame P) {J : Type*} [Fintype J] {K : J → Body n}

theorem intervals_closed_cover (V : PolytopeVertices K) (U : Finset (Dir n)) {s : ℝ}
    (hs : s ∈ Icc (-(Real.pi/2)) (Real.pi/2)) :
    ∃ z ∈ F.angularIntervals V U, s ∈ Icc z.1 z.2 := by
  classical
  let B := F.angularCuts V U
  have ha : -(Real.pi/2) ∈ B := Finset.mem_insert_self _ _
  have hb : Real.pi/2 ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨l,hl,r,hr,lt,gap,inside⟩ := finite_adjacent_cover B ha hb (by linarith [Real.pi_pos]) hs
  exact ⟨(l,r),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl,hr⟩,lt,gap⟩,inside⟩

theorem spherical_cover (u : Dir n) (hu : u.val ∈ P) :
    ∃ (b : Bool) (t : ℝ), t ∈ Icc (-(Real.pi/2)) (Real.pi/2) ∧
      (if b then F else F.reverse).spherical t = u := by
  rcases F.cover u hu with h|h|⟨t,rfl⟩|⟨t,rfl⟩
  · refine ⟨true,Real.pi/2,⟨by linarith [Real.pi_pos],le_rfl⟩,Subtype.ext ?_⟩
    simpa [CircleFrame.spherical,circle] using h.symm
  · refine ⟨true,-(Real.pi/2),⟨le_rfl,by linarith [Real.pi_pos]⟩,Subtype.ext ?_⟩
    simpa [CircleFrame.spherical,circle] using h.symm
  · exact ⟨true,Real.arctan t,⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩,(F.dir_eq_atan t).symm⟩
  · exact ⟨false,Real.arctan t,⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩,(F.reverse.dir_eq_atan t).symm⟩

end CircleFrame

namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)

theorem circle_covered (A : Body d) (P : H.planes) (u : Dir (k+2)) (hu : u.val ∈ P.val) :
    ∃ i : H.Edge, ∃ s ∈ Icc 0 ((H.directions A).len i), (H.directions A).unitArc i s = u := by
  let F := circleFrame P.val (H.rank _ P.property)
  obtain ⟨b,t,ht,hdir⟩ := F.spherical_cover u hu
  obtain ⟨z,hz,hin⟩ := (H.frame P b).intervals_closed_cover H.vertices H.marks ht
  let i : H.Edge := ⟨P,b,⟨z,hz⟩⟩
  refine ⟨i,t-z.1,⟨sub_nonneg.mpr hin.1,sub_le_sub_right hin.2 _⟩,?_⟩
  rw [H.directions_arc]
  change (H.frame P b).spherical (t-z.1+z.1) = u
  rw [sub_add_cancel]
  exact hdir

end EquatorialSubdivision
end AFStability.Graph
