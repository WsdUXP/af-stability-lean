import AFStability.GraphArcUnique
import AFStability.GraphGlobalCones
import AFPart2.InnerPolytope

/-! A finite polytope whose normal cone at the origin is a prescribed
minor spherical arc. Opposite basis points enforce its two-dimensional
linear span; two more inequalities enforce its endpoints. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

theorem normal_hull_zero_iff (S : Finset (Space n)) (h0 : 0 ∈ S) (w : Dir n) :
    w ∈ normalsAt (hullBody S ⟨0,h0⟩) 0 ↔ ∀ x ∈ S, inner ℝ w.val x ≤ 0 := by
  let K := hullBody S ⟨0,h0⟩
  have sub : (S : Set (Space n)) ⊆ K.carrier := subset_convexHull _ _
  constructor
  · intro hn x hx
    have eq : supportFn K w = 0 := by simpa [linearFn] using (Eq.symm hn : supportFn K w = linearFn 0 w)
    have le := inner_le_supportFn K w (sub hx)
    simpa [linearFn,eq,real_inner_comm x w.val] using le
  · intro hn
    have hK : K.carrier ⊆ {x | inner ℝ w.val x ≤ 0} :=
      convexHull_min hn (convex_halfSpace_le (innerSL ℝ w.val).toLinearMap.isLinear 0)
    obtain ⟨x,hx,he⟩ := exists_supportPoint K w
    have ub : supportFn K w ≤ 0 := he ▸ (show linearFn x w ≤ 0 by simpa [linearFn,real_inner_comm x w.val] using hK hx)
    change linearFn 0 w = supportFn K w
    exact (inner_le_supportFn K w (sub h0)).antisymm (by simpa [linearFn] using ub)

theorem polytope_for_twoCone {u v : Dir n} (q : MinorArc u v) :
    ∃ K : Body n, isPoly K ∧ 0 ∈ K.carrier ∧ normalsAt K 0 = twoCone u v := by
  classical
  let W := (ℝ ∙ u.val) ⊔ (ℝ ∙ v.val)
  let b := Module.finBasis ℝ Wᗮ
  let g (i : Fin (Module.finrank ℝ Wᗮ)) : Space n := (b i).val
  let c := inner ℝ u.val v.val
  let d₁ := c • u.val - v.val
  let d₂ := c • v.val - u.val
  let S := insert (0 : Space n) (insert d₁ (insert d₂
    (Finset.univ.image g ∪ Finset.univ.image (fun i => -g i))))
  have h0 : 0 ∈ S := Finset.mem_insert_self _ _
  let K := hullBody S ⟨0,h0⟩
  refine ⟨K,⟨S,rfl⟩,subset_convexHull ℝ (S : Set (Space n)) h0,?_⟩
  have neg : c^2-1 < 0 := by
    have s := Real.sin_pos_of_pos_of_lt_pi q.positive q.short
    have h := Real.sin_sq_add_cos_sq q.length
    rw [q.cos_length] at h
    dsimp [c]
    nlinarith [sq_pos_of_pos s]
  have uu : inner ℝ u.val u.val = 1 := by simp
  have vv : inner ℝ v.val v.val = 1 := by simp
  have vu : inner ℝ v.val u.val = c := real_inner_comm _ _
  have ev₁ (s t : ℝ) : inner ℝ (s • u.val + t • v.val) d₁ = t*(c^2-1) := by
    simp only [d₁,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,uu,vv,vu]
    dsimp [c]; ring
  have ev₂ (s t : ℝ) : inner ℝ (s • u.val + t • v.val) d₂ = s*(c^2-1) := by
    simp only [d₂,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,uu,vv,vu]
    dsimp [c]; ring
  ext w
  rw [show K = hullBody S ⟨0,h0⟩ from rfl,normal_hull_zero_iff S h0 w]
  constructor
  · intro hs
    have hb (i) : inner ℝ w.val (g i) = 0 := by
      have hp := hs (g i) (by simp [S])
      have hm := hs (-g i) (by simp [S])
      exact le_antisymm hp (by simpa using hm)
    let L : Wᗮ →ₗ[ℝ] ℝ := (innerSL ℝ w.val).toLinearMap.comp Wᗮ.subtype
    have hL : L = 0 := b.ext (fun i => hb i)
    have hw : w.val ∈ W := by
      rw [← Submodule.orthogonal_orthogonal W]
      apply (Submodule.mem_orthogonal _ _).mpr
      intro y hy
      exact (real_inner_comm _ _).trans (LinearMap.congr_fun hL ⟨y,hy⟩)
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hw
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have p₁ := hs d₁ (by simp [S])
    have p₂ := hs d₂ (by simp [S])
    rw [←he,ev₁] at p₁
    rw [←he,ev₂] at p₂
    exact ⟨s,nonneg_of_mul_nonpos_left p₂ neg,t,nonneg_of_mul_nonpos_left p₁ neg,he.symm⟩
  · rintro ⟨s,hs,t,ht,he⟩ x hx
    have hw : w.val ∈ W := he ▸ (Submodule.add_mem_sup
      (Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)))
    have orth (i) : inner ℝ w.val (g i) = 0 := (Submodule.mem_orthogonal _ _).mp (b i).property _ hw
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hx
    rcases hx with rfl | rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp
    · rw [he,ev₁]; exact mul_nonpos_of_nonneg_of_nonpos ht neg.le
    · rw [he,ev₂]; exact mul_nonpos_of_nonneg_of_nonpos hs neg.le
    · exact (orth i).le
    · simp [orth]

end AFStability.Graph
