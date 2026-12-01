import AFStability.PolytopeGeometryHalfspaces
import AFPart2.FaceDescent
import AFPart2.StageFan

/-! Simplicity under equality of normal fans. A compatible polytope is a
Minkowski summand of a positive multiple of a simple refining polytope.
This forces inclusion of facet normals through the exposed-face dimensions. -/
noncomputable section
namespace AFStability.Quantitative
open Set AFPart2 AFPart2.Geometry
open scoped Pointwise
variable {n : ℕ}

theorem direction_full_of_interior {A : Body n} (hi : (interior A.carrier).Nonempty) : direction A = ⊤ := by
  have h : (interior (convexHull ℝ A.carrier)).Nonempty := by rwa [A.convex'.convexHull_eq]
  have h' := (interior_convexHull_nonempty_iff_affineSpan_eq_top).mp h
  have hh := congrArg AffineSubspace.direction h'
  simpa only [direction_affineSpan,AffineSubspace.direction_top] using hh

theorem facet_subset_of_refining_simple {A R : Body n} (hr : simple R) (href : refines R A) :
    facetNormals A ⊆ facetNormals R := by
  let HR := facetHalfspacesOfFullPolytope R hr.1 hr.2.1
  let rays := generation_of_independent_active_normals HR (simple_incident_independent HR hr)
  obtain ⟨V,hV,hVR,hcover⟩ := normal_cover_of_poly hr.1
  let G : NormalConeGenerators R := ⟨V,hV,hVR,hcover,rays.rays,fun x hx => rays.generate x (hVR _ hx)⟩
  obtain ⟨K,c,_,hc,h⟩ := liftPL_on_generated_fan G ((-1:ℝ) • supportFn A)
    (pl_smul (-1:ℝ) (supportFn_PL_of_refines href))
  let t := c+1
  have ht : 0 < t := by dsimp [t]; linarith
  have eq : A+(K+R) = t • R := by
    apply supportFn_injective
    ext u
    have hu := h u
    simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul] at hu
    simp only [supportFn_add,supportFn_pos_smul ht.le,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    dsimp [t]; linarith
  have dir_add (B Z : Body n) : direction B ≤ direction (B+Z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨z,hz⟩ := Z.nonempty
    apply Submodule.subset_span
    exact ⟨x+z,Set.add_mem_add hx hz,y+z,Set.add_mem_add hy hz,by simp⟩
  have dir_scale (B : Body n) : direction (t • B) ≤ direction B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    change t • x - t • y ∈ direction B
    rw [← smul_sub]
    exact (direction B).smul_mem _ (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
  intro u hu
  have hdir := dir_add (exposedBody A u) (exposedBody (K+R) u)
  rw [← exposedBody_add,eq,exposedBody_smul _ _ ht] at hdir
  have le := Submodule.finrank_mono (hdir.trans (dir_scale _))
  obtain ⟨o,ρ,hρ,hball⟩ := Polar.interior_ball R hr.2.1
  have hmax := Submodule.finrank_le (Polar.faceSpan R o u)
  rw [Polar.finrank_faceSpan u (Polar.gap_pos hρ hball u),finrank_euclideanSpace_fin] at hmax
  change Module.finrank ℝ (direction (exposedBody A u)) + 1 = n at hu
  change Module.finrank ℝ (direction (exposedBody R u)) + 1 = n
  exact Nat.le_antisymm hmax (hu.symm.le.trans (Nat.add_le_add_right le 1))

/-- The n incident facets criterion transfers to every full-dimensional
polytope with the same fan as a simple polytope. -/
theorem simple_of_equal_fans {A R : Body n} (hp : isPoly A) (full : direction A = ⊤)
    (hr : simple R) (ar : refines A R) (ra : refines R A) : simple A := by
  classical
  let H := facetHalfspacesOfFullPolytope A hp full
  let HR := facetHalfspacesOfFullPolytope R hr.1 hr.2.1
  have fac := facet_subset_of_refining_simple hr ra
  refine ⟨hp,full,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := ar x (extremePoints_subset hx)
  let inject (i : incident A x) : incident R y := ⟨i.val,hxy i.property.1,fac i.property.2⟩
  have hi : Function.Injective inject := fun i j h => Subtype.ext (congrArg (fun z : incident R y => z.val) h)
  have lin := (simple_incident_independent HR hr y hy).comp inject hi
  letI : Fintype (incident A x) := ((Polar.finite_facetNormals A hp full).subset inter_subset_right).fintype
  let b := Module.Basis.mk (v:=fun i : incident A x => (i.val : Space n)) lin (extreme_active_spans H hx).ge
  have hc := Module.finrank_eq_card_basis b
  change (incident A x).ncard = n
  have hcard : Fintype.card (incident A x) = n := by
    simpa only [finrank_euclideanSpace_fin] using hc.symm
  simpa [Set.ncard,← Nat.card_eq_fintype_card] using hcard

end AFStability.Quantitative
