import AFStability.GraphEquatorialCircles

/-! The two semicircles of each fixed carrier plane are divided into a
finite list of literal angular intervals. A marked direction in the
interior of a semicircle (including each marked ray end) is a cut. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

namespace CircleFrame
variable {P : Submodule ℝ (Space n)} (F : CircleFrame P)

def spherical (θ : ℝ) : Dir n := ⟨circle F.p F.q θ,by simpa using circle_norm F.p F.q F.unitP F.unitQ F.orth θ⟩

theorem spherical_mem (θ : ℝ) : (F.spherical θ).val ∈ P :=
  P.add_mem (P.smul_mem _ F.hp) (P.smul_mem _ F.hq)

theorem dir_eq_atan (t : ℝ) : F.dir t = F.spherical (Real.arctan t) := by
  apply Subtype.ext; simp [dir,spherical,semicircleDir,angle]

theorem spherical_eq_dir {θ : ℝ} (h : θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    F.spherical θ = F.dir (Real.tan θ) := by
  rw [F.dir_eq_atan,Real.arctan_tan (by linarith [h.1]) h.2]

variable {J : Type*} [Fintype J] {C : J → Body n}

def angularCuts (V : PolytopeVertices C) (U : Finset (Dir n)) : Finset ℝ := by
  classical
  let marks := U.image (fun u => inner ℝ F.q u.val / inner ℝ F.p u.val)
  exact insert (-(Real.pi/2)) (insert (Real.pi/2)
    (insert 0 (((V.semicircleCuts F.p F.q) ∪ marks).image Real.arctan)))

theorem mark_is_cut (V : PolytopeVertices C) {U : Finset (Dir n)} {t : ℝ}
    (h : F.dir t ∈ U) : Real.arctan t ∈ F.angularCuts V U := by
  classical
  apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  exact ⟨t,Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,h,F.parameter t⟩)),rfl⟩

theorem cuts_bounded (V : PolytopeVertices C) (U : Finset (Dir n)) (x : ℝ)
    (hx : x ∈ F.angularCuts V U) : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
  classical
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨le_rfl,by linarith [Real.pi_pos]⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨by linarith [Real.pi_pos],le_rfl⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · constructor <;> linarith [Real.pi_pos]
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan t],(Real.arctan_lt_pi_div_two t).le⟩

/-- All consecutive pairs of cuts in angular coordinates, with each open
interval appearing only once. -/
def angularIntervals (V : PolytopeVertices C) (U : Finset (Dir n)) : Finset (ℝ × ℝ) := by
  classical
  let B := F.angularCuts V U
  exact (B.product B).filter (fun x => x.1 < x.2 ∧ ∀ t ∈ B, t ∉ Ioo x.1 x.2)

theorem interval_short (V : PolytopeVertices C) (U : Finset (Dir n)) {z : ℝ × ℝ}
    (hz : z ∈ F.angularIntervals V U) : z.2-z.1 < Real.pi := by
  classical
  obtain ⟨mem,_,avoids⟩ := Finset.mem_filter.mp hz
  obtain ⟨left,right⟩ := Finset.mem_product.mp mem
  have lo := (F.cuts_bounded V U _ left).1
  have hi := (F.cuts_bounded V U _ right).2
  have zeroCut : 0 ∈ F.angularCuts V U := by simp [angularCuts]
  by_cases h : z.1 < 0
  · have nonpos : z.2 ≤ 0 := le_of_not_gt fun h' => avoids 0 zeroCut ⟨h,h'⟩
    linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

theorem intervals_cover (V : PolytopeVertices C) (U : Finset (Dir n)) {s : ℝ}
    (hs : s ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) (h : s ∉ F.angularCuts V U) :
    ∃ z ∈ F.angularIntervals V U, s ∈ Ioo z.1 z.2 := by
  classical
  let B := F.angularCuts V U
  let L := B.filter (· ≤ s)
  let R := B.filter (s ≤ ·)
  have hl : L.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hs.1.le⟩⟩
  have hr : R.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hs.2.le⟩⟩
  let x := L.max' hl
  let y := R.min' hr
  have l := Finset.mem_filter.mp (L.max'_mem hl)
  have r := Finset.mem_filter.mp (R.min'_mem hr)
  have hx : x < s := lt_of_le_of_ne l.2 (fun he => h (he ▸ l.1))
  have hy : s < y := lt_of_le_of_ne r.2 (fun he => h (he ▸ r.1))
  refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨l.1,r.1⟩,hx.trans hy,?_⟩,hx,hy⟩
  intro t ht inside
  obtain hl' | hr' := le_total t s
  · exact (not_le_of_gt inside.1) (Finset.le_max' L t (Finset.mem_filter.mpr ⟨ht,hl'⟩))
  · exact (not_le_of_gt inside.2) (Finset.min'_le R t (Finset.mem_filter.mpr ⟨ht,hr'⟩))

theorem exposed_constant (V : PolytopeVertices C) (U : Finset (Dir n))
    {z : ℝ × ℝ} (hz : z ∈ F.angularIntervals V U) (s t : ℝ)
    (hs : s ∈ Ioo z.1 z.2) (ht : t ∈ Ioo z.1 z.2) (j : J) :
    exposedBody (C j) (F.spherical s) = exposedBody (C j) (F.spherical t) := by
  classical
  obtain ⟨mem,_,avoids⟩ := Finset.mem_filter.mp hz
  obtain ⟨hleft,hright⟩ := Finset.mem_product.mp mem
  have eb := F.cuts_bounded V U _ hleft
  have ee := F.cuts_bounded V U _ hright
  have inside (r : ℝ) (hr : r ∈ Ioo z.1 z.2) : r ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨eb.1.trans_lt hr.1,hr.2.trans_le ee.2⟩
  have ordered (s t : ℝ) (hs : s ∈ Ioo z.1 z.2) (ht : t ∈ Ioo z.1 z.2) (st : s ≤ t) :
      exposedBody (C j) (F.spherical s) = exposedBody (C j) (F.spherical t) := by
    rw [F.spherical_eq_dir (inside s hs),F.spherical_eq_dir (inside t ht)]
    apply V.exposed_eq_on_semicircle_arcs
    · exact Real.strictMonoOn_tan.monotoneOn (by simpa [neg_div] using inside s hs)
        (by simpa [neg_div] using inside t ht) st
    intro w hw hmem
    have H : Real.arctan w ∈ F.angularCuts V U :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w,Finset.mem_union_left _ hw,rfl⟩)))
    apply avoids _ H
    have lo := Real.arctan_mono hmem.1
    have hi := Real.arctan_mono hmem.2
    rw [Real.arctan_tan (by linarith [(inside s hs).1]) (inside s hs).2] at lo
    rw [Real.arctan_tan (by linarith [(inside t ht).1]) (inside t ht).2] at hi
    exact ⟨hs.1.trans_le lo,hi.trans_lt ht.2⟩
  rcases le_total s t with h|h
  · exact ordered s t hs ht h
  · exact (ordered t s ht hs h).symm

end CircleFrame
end AFStability.Graph
