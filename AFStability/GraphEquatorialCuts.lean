import AFStability.GraphFacePatterns
import AFStability.GraphChart

/-! A finite angular subdivision on a fixed equatorial two-plane. On each
open arc the exposed faces of all outside polytopes are constant. The cuts
are the pairwise ties of vertices in the affine chart of a semicircle. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

def semicircleDir (p q : Space n) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (orth : inner ℝ p q = 0) (t : ℝ) : Dir n :=
  ⟨circle p q (angle 1 t),by simpa using circle_norm p q hp hq orth (angle 1 t)⟩

private theorem semicircle_test (p q : Space n) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (orth : inner ℝ p q = 0) (z : Space n) (t : ℝ) :
    0 ≤ inner ℝ z (semicircleDir p q hp hq orth t).val ↔ 0 ≤ inner ℝ z p + t*inner ℝ z q := by
  have he := circle_angle (by norm_num : (0:ℝ) < 1) p q t
  simp only [inv_one,one_smul] at he
  change 0 ≤ inner ℝ z (circle p q (angle 1 t)) ↔ _
  rw [he,real_inner_smul_right,inner_add_right,real_inner_smul_right]
  have hr : 0 < radius 1 t := Real.sqrt_pos.mpr (by positivity)
  exact mul_nonneg_iff_of_pos_left (inv_pos.mpr hr)

private theorem affine_sign {a b s t : ℝ} (hst : s ≤ t) (hcut : ¬ -a/b ∈ Icc s t) :
    0 ≤ a+s*b ↔ 0 ≤ a+t*b := by
  by_cases hb : b = 0
  · simp [hb]
  let r := -a/b
  have he (x : ℝ) : a+x*b = (x-r)*b := by dsimp [r]; field_simp; ring
  have hn : r < s ∨ t < r := by
    by_cases h : s ≤ r
    · exact Or.inr (lt_of_not_ge (fun hh => hcut ⟨h,hh⟩))
    · exact Or.inl (lt_of_not_ge h)
  rw [he s,he t]
  obtain hn | hn := hn
  · rw [mul_nonneg_iff_of_pos_left (sub_pos.mpr hn),mul_nonneg_iff_of_pos_left (sub_pos.mpr (hn.trans_le hst))]
  · have hs' := sub_neg.mpr (hst.trans_lt hn)
    have ht' := sub_neg.mpr hn
    simp [mul_nonneg_iff,not_le_of_gt hs',not_le_of_gt ht',hs'.le,ht'.le]

namespace PolytopeVertices
variable {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)

def semicircleCuts (p q : Space n) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun i : P.Row =>
    -(inner ℝ (i.2.1.val-i.2.2.val) p) / inner ℝ (i.2.1.val-i.2.2.val) q)

omit [Fintype J] in
private theorem maximizes_iff (j : J) (u : Dir n) (x : ↥(P.nodes j)) :
    inner ℝ x.val u.val = supportFn (C j) u ↔ ∀ y : ↥(P.nodes j), 0 ≤ inner ℝ (x.val-y.val) u.val := by
  obtain ⟨m,hm,he,ht⟩ := P.maxEq j u.val
  change inner ℝ m u.val = supportFn (C j) u at he
  constructor
  · intro hx y
    rw [inner_sub_left,hx,←he]; exact sub_nonneg.mpr (ht _ y.property)
  · intro h
    have hh := h ⟨m,hm⟩
    rw [inner_sub_left] at hh
    exact (le_antisymm (ht _ x.property) (sub_nonneg.mp hh)).trans he

/-- Distinct directions in the same interval between consecutive cuts have
exactly the same exposed faces, including along persistent vertex ties. -/
theorem exposed_eq_on_semicircle_arcs (p q : Space n) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (orth : inner ℝ p q = 0) {s t : ℝ} (hst : s ≤ t)
    (avoid : ∀ r ∈ P.semicircleCuts p q, r ∉ Icc s t) (j : J) :
    exposedBody (C j) (semicircleDir p q hp hq orth s) =
      exposedBody (C j) (semicircleDir p q hp hq orth t) := by
  classical
  let u := semicircleDir p q hp hq orth
  apply P.exposed_eq_of_same_pattern
  ext x
  simp only [activeNodes,Finset.mem_filter]
  apply and_congr_right
  intro hx
  let z : ↥(P.nodes j) := ⟨x,hx⟩
  rw [P.maximizes_iff j (u s) z,P.maximizes_iff j (u t) z]
  apply forall_congr'
  intro y
  let v := x-y.val
  rw [semicircle_test p q hp hq orth v s,semicircle_test p q hp hq orth v t]
  apply affine_sign hst
  exact avoid _ (Finset.mem_image.mpr ⟨(⟨j,z,y⟩ : P.Row),Finset.mem_univ _,rfl⟩)

end PolytopeVertices
end AFStability.Graph
