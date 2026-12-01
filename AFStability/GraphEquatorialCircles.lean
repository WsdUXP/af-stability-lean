import AFStability.GraphEquatorialCuts
import AFStability.GraphEquatorialStrata

/-! Fixed carrier circles for the equatorial graph. Each positive
codimension-two face weight occurs in a member of this finite family.
Two semicircles and their two endpoints cover the entire carrier circle. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {k n d : ℕ}

structure CircleFrame (P : Submodule ℝ (Space n)) where
  p : Space n
  q : Space n
  hp : p ∈ P
  hq : q ∈ P
  unitP : ‖p‖ = 1
  unitQ : ‖q‖ = 1
  orth : inner ℝ p q = 0
  coords : ∀ x ∈ P, ∃ a b : ℝ, x = a • p + b • q

def circleFrame (P : Submodule ℝ (Space n)) (rank : Module.finrank ℝ P = 2) : CircleFrame P := by
  let B := (stdOrthonormalBasis ℝ P).reindex (finCongr rank)
  refine ⟨(B 0).val,(B 1).val,(B 0).property,(B 1).property,
    B.orthonormal.norm_eq_one 0,B.orthonormal.norm_eq_one 1,
    B.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),?_⟩
  intro x hx
  let y : P := ⟨x,hx⟩
  have he := B.sum_repr y
  rw [Fin.sum_univ_two] at he
  exact ⟨_,_,(congrArg Subtype.val he).symm⟩

namespace CircleFrame
variable {P : Submodule ℝ (Space n)} (F : CircleFrame P)

def reverse : CircleFrame P where
  p := -F.p
  q := F.q
  hp := P.neg_mem F.hp
  hq := F.hq
  unitP := by simp [F.unitP]
  unitQ := F.unitQ
  orth := by simp [F.orth]
  coords x hx := by obtain ⟨a,b,he⟩ := F.coords x hx; exact ⟨-a,b,by simpa using he⟩

def dir := semicircleDir F.p F.q F.unitP F.unitQ F.orth

private theorem dir_val (t : ℝ) : (F.dir t).val = (radius 1 t)⁻¹ • (F.p+t • F.q) := by
  simpa only [inv_one,one_smul] using circle_angle (by norm_num : (0:ℝ) < 1) F.p F.q t

theorem mem_plane (t : ℝ) : (F.dir t).val ∈ P := by
  rw [F.dir_val]; exact P.smul_mem _ (P.add_mem F.hp (P.smul_mem _ F.hq))

theorem parameter (t : ℝ) :
    inner ℝ F.q (F.dir t).val / inner ℝ F.p (F.dir t).val = t := by
  rw [F.dir_val]
  have rev : inner ℝ F.q F.p = 0 := (real_inner_comm _ _).trans F.orth
  have hrad : 0 < radius 1 t := Real.sqrt_pos.mpr (by positivity)
  simp [real_inner_smul_right,inner_add_right,rev,F.orth,F.unitP,F.unitQ]
  field_simp

private theorem cover_pos (u : Dir n) (a b : ℝ) (ha : 0 < a)
    (hu : u.val = a • F.p+b • F.q) : u = F.dir (b/a) := by
  let t := b/a
  let r := radius 1 t
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : u.val = (a*r) • (F.dir t).val := by
    rw [F.dir_val,smul_smul]
    have hr' : a*r*(radius 1 t)⁻¹ = a := by change a*r*r⁻¹=a; field_simp
    rw [hr',smul_add,smul_smul,show a*t=b by dsimp [t]; field_simp]
    exact hu
  have hscalar : a*r=1 := by
    have hh := congrArg norm he
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hr,eq_comm] using hh
  exact Subtype.ext (hscalar ▸ he |>.trans (one_smul ℝ _))

theorem cover (u : Dir n) (hu : u.val ∈ P) :
    u.val = F.q ∨ u.val = -F.q ∨ u ∈ range F.dir ∨ u ∈ range F.reverse.dir := by
  obtain ⟨a,b,he⟩ := F.coords _ hu
  obtain h | h | h := lt_trichotomy a 0
  · right; right; right
    refine ⟨_,(F.reverse.cover_pos u (-a) b (neg_pos.mpr h) ?_).symm⟩
    simpa [reverse] using he
  · subst a
    simp only [zero_smul,zero_add] at he
    have hb : |b|=1 := by have H := congrArg norm he; simpa [norm_smul,F.unitQ,Real.norm_eq_abs,eq_comm] using H
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h] at hb; left; simpa [hb] using he
    · rw [abs_of_nonpos h] at hb; right; left
      have hh : b = -1 := by linarith
      simpa [hh] using he
  · exact Or.inr (Or.inr (Or.inl ⟨_,(F.cover_pos u _ _ h he).symm⟩))

end CircleFrame

/-- Pairwise vertex ties and any prescribed finite set of marked directions
give a fixed subdivision of each carrier circle. -/
theorem finite_equatorial_carriers {C : Refs k} (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (hp : ∀ i ∉ a.val, isPoly (C i)) :
    ∃ planes : Finset (Submodule ℝ (Space (k+2))),
      (∀ P ∈ planes, Module.finrank ℝ P = 2 ∧ P ≤ (blockSpace C a.val)ᗮ) ∧
      ∀ (u v : Dir (k+2)), u.val ∈ (blockSpace C a.val)ᗮ →
        v.val ∈ (blockSpace C a.val)ᗮ → outsideFaces a u = outsideFaces a v →
        Module.finrank ℝ (twoNormalPlane u v) = 2 → ∀ A : Body d,
        projectedEdgeVolume (twoNormalPlane u v)
          (fun j => exposedBody (intrinsicReplacement C a e A j) u) ≠ 0 → twoNormalPlane u v ∈ planes := by
  classical
  let V := verticesOfPoly (fun i : Outside a.val => C i.val) (fun i => hp _ i.property)
  let S := (fun T => (equatorialFaceSpan a T)ᗮ) '' range (outsideFaces a)
  have fs : S.Finite := V.finite_exposed_tuples.image _
  let F := fs.toFinset.filter (fun P : Submodule ℝ (Space (k+2)) => Module.finrank ℝ P = 2)
  refine ⟨F,?_,?_⟩
  · intro P h
    obtain ⟨mem,rank⟩ := Finset.mem_filter.mp h
    obtain ⟨T,_,rfl⟩ := fs.mem_toFinset.mp mem
    exact ⟨rank,Submodule.orthogonal_le (le_sup_left : blockSpace C a.val ≤ equatorialFaceSpan a T)⟩
  · intro u v hu hv hs rank A nz
    have he := equatorial_plane_of_nonzero a e A u v hu hv hs rank nz
    exact Finset.mem_filter.mpr ⟨fs.mem_toFinset.mpr ⟨_,mem_range_self u,he.symm⟩,rank⟩

/-- When the transverse space is a line it contains no equatorial edge plane. -/
theorem no_equatorial_edge_of_rank_one {C : Refs k} (a : MaxBlock C)
    (rank : Module.finrank ℝ (blockSpace C a.val)ᗮ ≤ 1) {u v : Dir (k+2)}
    (hu : u.val ∈ (blockSpace C a.val)ᗮ) (hv : v.val ∈ (blockSpace C a.val)ᗮ) :
    Module.finrank ℝ (twoNormalPlane u v) ≠ 2 := by
  have inc : twoNormalPlane u v ≤ (blockSpace C a.val)ᗮ := Submodule.span_le.mpr (by
    intro x hx; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl; exact hu; exact hv)
  have := Submodule.finrank_mono inc
  omega

end AFStability.Graph
