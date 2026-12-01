import AFPart2.FanLifting

/-! # Finite normal-cone generators and their intersections

When a nonnegative ray expansion belongs to a second normal cone, equality of
its support bounds forces every active ray into that second cone. This proves
the compatibility used for simplicial interpolation directly. -/

noncomputable section
namespace AFPart2.Geometry
open Set
variable {n : ℕ}

/-- Normal cones of a finite vertex description cover the sphere, including
lower-dimensional polytopes. -/
theorem normal_cover_of_poly {R : Body n} (hr : isPoly R) :
    ∃ V : Finset (Space n), V.Nonempty ∧ (∀ x ∈ V, x ∈ R.carrier) ∧
      ∀ u, ∃ x ∈ V, u ∈ normalsAt R x := by
  classical
  obtain ⟨V, hv⟩ := hr
  have hne : V.Nonempty := by
    by_contra hn
    have h := R.nonempty'
    rw [hv, Finset.not_nonempty_iff_eq_empty.mp hn] at h
    simp at h
  have hsub (x : Space n) (hx : x ∈ V) : x ∈ R.carrier := hv ▸ subset_convexHull _ _ hx
  refine ⟨V,hne,hsub,?_⟩
  intro u
  obtain ⟨x,hx,hmax⟩ := V.exists_max_image (fun z => linearFn z u) hne
  let ψ := (innerSL ℝ (u : Space n)).toLinearMap
  have hhalf : R.carrier ⊆ {y | ψ y ≤ linearFn x u} := by
    rw [hv]
    apply convexHull_min _ (convex_halfSpace_le ψ.isLinear _)
    intro y hy
    change inner ℝ (u : Space n) y ≤ _
    rw [real_inner_comm]
    exact hmax y hy
  obtain ⟨z,hz,he⟩ := exists_supportPoint R u
  refine ⟨x,hx, le_antisymm (inner_le_supportFn R u (hsub x hx)) ?_⟩
  rw [← he, real_inner_comm]
  exact hhalf hz

/-- The usual finite positive generation of each normal cone by its incident
facet normals. -/
structure FacetRayGeneration (R : Body n) where
  rays : Finset (Dir n)
  facets : (rays : Set (Dir n)) = facetNormals R
  generate : ∀ x ∈ R.carrier, ∀ u ∈ normalsAt R x,
    ∃ c : ↥rays → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≠ 0 → i.val ∈ normalsAt R x) ∧
      (u : Space n) = ∑ i, c i • (i.val : Space n)

/-- The common rays span every direction in the intersection of the two cones. -/
theorem common_rays_span_normal_overlap {R : Body n} (F : FacetRayGeneration R)
    (x : Space n) (hx : x ∈ R.carrier) (y : Space n) (hy : y ∈ R.carrier)
    (u : Dir n) (hu : u ∈ normalsAt R x ∩ normalsAt R y) :
    (u : Space n) ∈ Submodule.span ℝ (Subtype.val '' (incident R x ∩ incident R y)) := by
  classical
  obtain ⟨c,hc,active,heu⟩ := F.generate x hx u hu.1
  let δ (i : ↥F.rays) := c i * (linearFn x i.val - linearFn y i.val)
  have hδ (i : ↥F.rays) : 0 ≤ δ i := by
    by_cases hz : c i = 0
    · simp [δ,hz]
    change 0 ≤ c i * (linearFn x i.val - linearFn y i.val)
    rw [show linearFn x i.val = supportFn R i.val from active i hz]
    exact mul_nonneg (hc i) (sub_nonneg.mpr (inner_le_supportFn R _ hy))
  have heval (z : Space n) : linearFn z u = ∑ i, c i * linearFn z i.val := by
    simp [linearFn,heu,inner_sum,real_inner_smul_right]
  have hxy : linearFn x u = linearFn y u := Eq.trans hu.1 (Eq.symm hu.2)
  rw [heval x,heval y] at hxy
  have hsum : ∑ i, δ i = 0 := by simp only [δ,mul_sub,Finset.sum_sub_distrib,hxy,sub_self]
  have hzeros := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hδ i)).mp hsum
  rw [heu]
  apply Submodule.sum_mem
  intro i _
  by_cases hz : c i = 0
  · simp [hz]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hi : i.val ∈ facetNormals R := F.facets ▸ i.property
  have hi' : linearFn y i.val = linearFn x i.val :=
    (sub_eq_zero.mp ((mul_eq_zero.mp (hzeros i (Finset.mem_univ i))).resolve_left hz)).symm
  exact ⟨i.val, ⟨⟨active i hz,hi⟩,⟨hi'.trans (active i hz),hi⟩⟩, rfl⟩

/-- Reduction to the ordinary normal fan facts used for the common simple
refinement: positive facet-ray generation, independence at each cone, and
mixed-area support on facet directions. -/
theorem fanPresentation_of_polyhedral_rays {k : ℕ} (C : Refs k) (R : Body (k+2))
    (hr : isPoly R) (μ : Body (k+2) → Area (k+2)) (ha : ∀ X, IsArea C X (μ X))
    (maximal : ∀ X, supp (μ X) ⊆ supp (μ (ball _)))
    (F : FacetRayGeneration R)
    (indep : ∀ x ∈ R.carrier, LinearIndependent ℝ (fun i : incident R x => (i.val : Space (k+2))))
    (hsupp : supp (μ R) ⊆ facetNormals R) : Nonempty (FanPresentation C R (μ R)) := by
  obtain ⟨V,hn,hV,hcover⟩ := normal_cover_of_poly hr
  have hfinite : (facetNormals R).Finite := F.facets ▸ F.rays.finite_toSet
  apply fanPresentation_from_normal_cones C R μ ha maximal hfinite
    ⟨indep, common_rays_span_normal_overlap F⟩ _ hsupp
  exact ⟨V,hn,hV,hcover,F.rays,fun x hx => F.generate x (hV x hx)⟩

end AFPart2.Geometry
