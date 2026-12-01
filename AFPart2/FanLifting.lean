import AFPart2.SimpleFan
import AFPart2.InnerPolytope

/-! # Convexifying a PL function on a finite normal fan

Adding a sufficiently large multiple of the polytope's own support function
makes all local linear pieces convex simultaneously. The positive gaps that
must be controlled form a finite list (one for each vertex and ray). -/

noncomputable section
namespace AFPart2.Geometry
open Set MeasureTheory Filter
variable {n : ℕ}

/-- A finite cover by normal cones and finite positive generators for them.
The vertices and rays may be redundant. -/
structure NormalConeGenerators (R : Body n) where
  vertices : Finset (Space n)
  nonempty : vertices.Nonempty
  inside : ∀ x ∈ vertices, x ∈ R.carrier
  cover : ∀ u : Dir n, ∃ x ∈ vertices, u ∈ normalsAt R x
  rays : Finset (Dir n)
  generate : ∀ x ∈ vertices, ∀ u ∈ normalsAt R x,
    ∃ c : ↥rays → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≠ 0 → i.val ∈ normalsAt R x) ∧
      (u : Space n) = ∑ i, c i • (i.val : Space n)

/-- To compare local linear pieces, it suffices to compare on the rays. -/
theorem le_on_cone_of_le_on_rays {R : Body n} (F : NormalConeGenerators R)
    {x v w : Space n} (hx : x ∈ F.vertices) (h : ∀ i : ↥F.rays, i.val ∈ normalsAt R x →
    linearFn v i.val ≤ linearFn w i.val) (u : Dir n) (hu : u ∈ normalsAt R x) :
    linearFn v u ≤ linearFn w u := by
  obtain ⟨c,hc,hactive,heu⟩ := F.generate x hx u hu
  change inner ℝ v (u : Space n) ≤ inner ℝ w (u : Space n)
  rw [heu, inner_sum, inner_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : c i = 0
  · simp [hz]
  simpa [real_inner_smul_right] using mul_le_mul_of_nonneg_left (h i (hactive i hz)) (hc i)

/-- A PL function is the difference of two actual support functions after
positive scaling, with an explicitly constructed finite-polytope numerator. -/
theorem liftPL_on_generated_fan {R : Body n} (F : NormalConeGenerators R)
    (f : Dir n → ℝ) (hf : PL R f) :
    ∃ (K : Body n) (c : ℝ), isPoly K ∧ 0 ≤ c ∧ ∀ u, f u = supportFn K u - c * supportFn R u := by
  classical
  let V := ↥F.vertices
  let I := ↥F.rays
  letI : Nonempty V := F.nonempty.to_subtype
  choose z hz using fun x : V => hf x.val (F.inside x.val x.property)
  let q (y : V) (i : I) := (linearFn (z y) i.val - f i.val) / (supportFn R i.val - linearFn y.val i.val)
  let c := ∑ y : V, ∑ i : I, |q y i|
  have cpos : 0 ≤ c := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hc (y : V) (i : I) : q y i ≤ c := calc
    _ ≤ |q y i| := le_abs_self _
    _ ≤ ∑ j : I, |q y j| := Finset.single_le_sum (f := fun j : I => |q y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ ≤ c := Finset.single_le_sum (f := fun w : V => ∑ j : I, |q w j|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ y)
  let vertex (y : V) := z y + c • y.val
  have ev (y : V) (u : Dir n) : linearFn (vertex y) u = linearFn (z y) u + c * linearFn y.val u := by
    simp [linearFn, vertex, inner_add_left, real_inner_smul_left]
  have hit (y : V) {u : Dir n} (hu : u ∈ normalsAt R y.val) :
      linearFn (vertex y) u = f u + c * supportFn R u := by
    rw [ev, ← hz y hu, show linearFn y.val u = supportFn R u from hu]
  have ray_bound (x y : V) (i : I) (hi : i.val ∈ normalsAt R x.val) :
      linearFn (vertex y) i.val ≤ linearFn (vertex x) i.val := by
    rw [hit x hi]
    by_cases hy : i.val ∈ normalsAt R y.val
    · rw [hit y hy]
    have h₀ := inner_le_supportFn R i.val (F.inside y.val y.property)
    have gap : 0 < supportFn R i.val - linearFn y.val i.val := sub_pos.mpr (lt_of_le_of_ne h₀ hy)
    have h := (div_le_iff₀ gap).mp (hc y i)
    rw [ev]
    linarith only [h]
  let pts := Finset.univ.image vertex
  have hpts : pts.Nonempty := Finset.univ_nonempty.image vertex
  let K := hullBody pts hpts
  refine ⟨K,c,⟨pts,rfl⟩,cpos,?_⟩
  intro u
  obtain ⟨x,hx,hu⟩ := F.cover u
  let a : V := ⟨x,hx⟩
  have hb (y : V) : linearFn (vertex y) u ≤ linearFn (vertex a) u :=
    le_on_cone_of_le_on_rays F hx (ray_bound a y) u hu
  let ψ := (innerSL ℝ (u : Space n)).toLinearMap
  have hs : K.carrier ⊆ {b | ψ b ≤ linearFn (vertex a) u} := by
    apply convexHull_min _ (convex_halfSpace_le ψ.isLinear _)
    intro b hb'
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb'
    change inner ℝ (u : Space n) (vertex y) ≤ _
    rw [real_inner_comm]
    exact hb y
  obtain ⟨b,hb',he⟩ := exists_supportPoint K u
  have upper : supportFn K u ≤ linearFn (vertex a) u := by
    rw [← he, real_inner_comm]
    exact hs hb'
  have ha : vertex a ∈ K.carrier := subset_convexHull _ _ (Finset.mem_image_of_mem vertex (Finset.mem_univ a))
  have lower := inner_le_supportFn K u ha
  change linearFn (vertex a) u ≤ supportFn K u at lower
  rw [le_antisymm upper lower, hit a hu]
  ring

/-- The geometric virtual lift required by the interpolation construction. -/
theorem virtual_of_PL_on_generated_fan {R : Body n} (F : NormalConeGenerators R)
    (f : Dir n → ℝ) (hf : PL R f) : ∃ p : Virtual n, eval p = f := by
  obtain ⟨K,c,_,_,h⟩ := liftPL_on_generated_fan F f hf
  refine ⟨atom K - c • atom R,?_⟩
  ext u
  simpa using (h u).symm

/-- When a test virtual function is nonnegative, pairing it with any genuine
convex body is nonnegative by the mixed-area representation. -/
private theorem nonneg_pair_atom {k : ℕ} (C : Refs k) (μ : Body (k+2) → Area (k+2))
    (ha : ∀ X, IsArea C X (μ X)) (v : Virtual (k+2)) (hv : ∀ u, 0 ≤ eval v u)
    (X : Body (k+2)) : 0 ≤ form C v (atom X) := by
  have h : 0 ≤ ((k+2:ℕ):ℝ) * form C v (atom X) := by
    rw [← virtual_area_representation C X (μ X) (ha X) v]
    exact integral_nonneg hv
  exact nonneg_of_mul_nonneg_right h (by positivity)

/-- The support of a signed PL pairing lies on the support of `S_(R,C)`.
Two-sided convexification supplies upper and lower bounds, so no signed
measure or pre-existing signed-support theorem is needed. -/
theorem facet_pairing_from_generated_fan {k : ℕ} (C : Refs k) {R : Body (k+2)}
    (F : NormalConeGenerators R) (μ : Body (k+2) → Area (k+2)) (ha : ∀ X, IsArea C X (μ X))
    (desc : ∀ z : Virtual (k+2), eval z = 0 → AFPart2.inRadical (form C) z)
    (p : Virtual (k+2)) (hp : PL R (eval p)) (v : Virtual (k+2))
    (hv : ∀ u ∈ supp (μ R), eval v u = 0) : form C v p = 0 := by
  have pairing (b : Virtual (k+2)) (hb : ∀ u, 0 ≤ eval b u)
      (hz : ∀ u ∈ supp (μ R), eval b u = 0) : form C b p = 0 := by
    have hR : form C b (atom R) = 0 := by
      have h := virtual_area_representation C R (μ R) (ha R) b
      have hzero : (∫ u, eval b u ∂((μ R) : Measure (Dir (k+2)))) = 0 :=
        integral_eq_zero_of_ae (by filter_upwards [ae_mem_supp (μ R)] with u hu using hz u hu)
      rw [hzero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
    have oneSide (t : Virtual (k+2)) (ht : PL R (eval t)) : 0 ≤ form C b t := by
      obtain ⟨K,c,_,_,he⟩ := liftPL_on_generated_fan F (eval t) ht
      have hdesc := desc (t - (atom K - c • atom R)) (by ext u; simp [he u])
      have heq : form C b t = form C b (atom K) := by
        have hq' := hdesc b
        simp [form_symm C t b, form_symm C (atom K) b, form_symm C (atom R) b, hR] at hq'
        exact sub_eq_zero.mp hq'
      rw [heq]
      exact nonneg_pair_atom C μ ha b hb K
    have hn : PL R (eval (-p)) := by simpa using pl_smul (-1:ℝ) hp
    exact le_antisymm (by simpa using oneSide (-p) hn) (oneSide p hp)
  obtain ⟨b,m,hb,hm⟩ := virtual_parts v
  have hbp := pairing b (fun u => hb u ▸ le_max_right _ _) (fun u hu => by simp [hb, hv u hu])
  have hmp := pairing m (fun u => hm u ▸ le_max_right _ _) (fun u hu => by simp [hm, hv u hu])
  have hdiff : eval (v-(b-m)) = 0 := by
    ext u
    simp only [map_sub, Pi.sub_apply, hb, hm, Pi.zero_apply]
    rcases le_total (eval v u) 0 with h | h <;> simp [h]
  simpa [hbp,hmp] using desc _ hdiff p

/-- End-to-end construction of the Section 4 PL presentation from a finite
simplicial normal fan. Apart from the normal fan's incidence and generation
facts, the only support input is the ordinary facet support of `S_(R,C)`.
The descent hypothesis follows from the mixed-area representation. -/
theorem fanPresentation_from_normal_cones {k : ℕ} (C : Refs k) (R : Body (k+2))
    (μ : Body (k+2) → Area (k+2)) (ha : ∀ X, IsArea C X (μ X))
    (maximal : ∀ X, supp (μ X) ⊆ supp (μ (ball _)))
    (finite : (facetNormals R).Finite) (H : SimplicialRays R) (F : NormalConeGenerators R)
    (hf : supp (μ R) ⊆ facetNormals R) : Nonempty (FanPresentation C R (μ R)) := by
  have desc (z : Virtual (k+2)) (hz : eval z = 0) : AFPart2.inRadical (form C) z :=
    inRadical_of_zero_on_maximal_support C _ μ ha maximal z (fun u _ => by simp [hz])
  exact fanPresentation_of_simplicial C R (μ R) finite H hf (virtual_of_PL_on_generated_fan F)
    (facet_pairing_from_generated_fan C F μ ha desc)

end AFPart2.Geometry
