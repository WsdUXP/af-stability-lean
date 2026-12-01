import AFPart2.PolytopalModel
import AFPart2.Fan
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Interpolation in a simplicial normal fan

Local linear forms extend arbitrary data on independent facet rays. They
glue because common rays span the overlap of two normal cones. Finite lifts
of the resulting cardinal functions form the PL space needed by Section 4.
The remaining polyhedral inputs are stated on ordinary faces and rays. -/

noncomputable section
namespace AFPart2.Geometry
open Set MeasureTheory
variable {n : ℕ}

/-- Interpolate prescribed values of a linear functional on independent
vectors. The conclusion is an actual Euclidean vector. -/
theorem interpolate_independent_vectors {I : Type*} (v : I → Space n)
    (h : LinearIndependent ℝ v) (a : I → ℝ) : ∃ z : Space n, ∀ i, inner ℝ z (v i) = a i := by
  let m := Finsupp.linearCombination ℝ v
  obtain ⟨g,hg⟩ := m.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp h))
  let φ := (Finsupp.linearCombination ℝ a).comp g
  let ℓ : StrongDual ℝ (Space n) := LinearMap.toContinuousLinearMap φ
  let e := InnerProductSpace.toDual ℝ (Space n)
  refine ⟨e.symm ℓ, fun i => ?_⟩
  have he : inner ℝ (e.symm ℓ) (v i) = ℓ (v i) := by
    change e (e.symm ℓ) (v i) = ℓ (v i)
    rw [e.apply_symm_apply]
  have hh := LinearMap.congr_fun hg (Finsupp.single i 1)
  change g (m (Finsupp.single i 1)) = _ at hh
  simp [m] at hh
  rw [he]
  change (Finsupp.linearCombination ℝ a) (g (v i)) = _
  simp [hh]

/-- Rays of the normal cone at `x`. -/
def incident (R : Body n) (x : Space n) := normalsAt R x ∩ facetNormals R

/-- Concrete simplicial fan conditions. The second condition is the linear
span consequence of generation of each common face by its common rays. -/
structure SimplicialRays (R : Body n) : Prop where
  independent : ∀ x ∈ R.carrier,
    LinearIndependent ℝ (fun i : incident R x => (i.val : Space n))
  overlap : ∀ x ∈ R.carrier, ∀ y ∈ R.carrier, ∀ u ∈ normalsAt R x ∩ normalsAt R y,
    (u : Space n) ∈ Submodule.span ℝ (Subtype.val '' (incident R x ∩ incident R y))

/-- Interpolation on every actual facet ray by a function linear on the actual
normal cones. The proof chooses support points, then shows independence of
that choice by linearity on the span of the common rays. -/
theorem simplicial_interpolation (R : Body n) (H : SimplicialRays R) (a : facetNormals R → ℝ) :
    ∃ f : Dir n → ℝ, PL R f ∧ ∀ i : facetNormals R, f i = a i := by
  classical
  let ray (x : R.carrier) (i : incident R x.val) : Space n := i.val
  choose z hz using fun x : R.carrier => interpolate_independent_vectors (ray x)
    (H.independent x x.property) (fun i => a ⟨i.val,i.property.2⟩)
  have compat (x y : R.carrier) (u : Dir n) (hx : u ∈ normalsAt R x.val) (hy : u ∈ normalsAt R y.val) :
      inner ℝ (z x) (u : Space n) = inner ℝ (z y) (u : Space n) := by
    let F := (innerSL ℝ (z x)).toLinearMap - (innerSL ℝ (z y)).toLinearMap
    have hin : Submodule.span ℝ (Subtype.val '' (incident R x.val ∩ incident R y.val)) ≤ F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, ⟨hix,hiy⟩, rfl⟩
      change inner ℝ (z x) (i : Space n) - inner ℝ (z y) (i : Space n) = 0
      exact sub_eq_zero.mpr ((hz x ⟨i,hix⟩).trans (hz y ⟨i,hiy⟩).symm)
    exact sub_eq_zero.mp (hin (H.overlap x x.property y y.property u ⟨hx,hy⟩))
  choose pt hpt hval using exists_supportPoint R
  let p (u : Dir n) : R.carrier := ⟨pt u,hpt u⟩
  have hi (u : Dir n) : u ∈ normalsAt R (p u).val := hval u
  refine ⟨fun u => linearFn (z (p u)) u, ?_, ?_⟩
  · intro x hx
    exact ⟨z ⟨x,hx⟩,fun u hu => compat (p u) ⟨x,hx⟩ u (hi u) hu⟩
  · intro i
    exact hz (p i) ⟨i.val,hi i,i.property⟩

/-- Construct the finite-dimensional space used by polytopal stability from
ray interpolation. The remaining lifting hypothesis says that a PL function
on the normal fan is a difference of support functions. The last hypothesis
is the classical support statement for signed PL mixed-area pairings. -/
theorem fanPresentation_of_simplicial {k : ℕ} (C : Refs k) (R : Body (k+2)) (ν : Area (k+2))
    (finite : (facetNormals R).Finite) (H : SimplicialRays R)
    (suppFacet : supp ν ⊆ facetNormals R)
    (liftPL : ∀ f, PL R f → ∃ p : Virtual (k+2), eval p = f)
    (facetPairing : ∀ p, PL R (eval p) → ∀ v, (∀ u ∈ supp ν, eval v u = 0) → form C v p = 0) :
    Nonempty (FanPresentation C R ν) := by
  classical
  let I := ↥(facetNormals R)
  letI : Fintype I := finite.fintype
  have nodal (i : I) : ∃ p : Virtual (k+2), PL R (eval p) ∧ ∀ u : I,
      eval p u.val = if u = i then 1 else 0 := by
    obtain ⟨f,hf,he⟩ := simplicial_interpolation R H (fun u => if u = i then 1 else 0)
    obtain ⟨p,hp⟩ := liftPL f hf
    exact ⟨p,hp ▸ hf,fun u => hp ▸ he u⟩
  choose hat hpl hhat using nodal
  let T : (I → ℝ) →ₗ[ℝ] Virtual (k+2) := ∑ i, (LinearMap.proj i).smulRight (hat i)
  have hT (a : I → ℝ) : T a = ∑ i, a i • hat i := by simp [T, LinearMap.sum_apply]
  have hnodal (a : I → ℝ) (i : I) : eval (T a) i.val = a i := by
    simp only [hT, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hhat]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  let E : Submodule ℝ (Virtual (k+2)) := {
    carrier := {v | PL R (eval v)}
    zero_mem' := by intro x hx; exact ⟨0,fun u _ => by simp [linearFn]⟩
    add_mem' := fun hx hy => by simpa using pl_add hx hy
    smul_mem' := fun c _ h => by simpa using pl_smul c h
  }
  let W := T.range ⊔ Submodule.span ℝ ({atom R} : Set (Virtual (k+2)))
  have hh (i : I) : hat i ∈ E := hpl i
  have hr : atom R ∈ E := by change PL R (eval (atom R)); simpa using supportFn_PL_of_refines (refines_refl R)
  have hWE : W ≤ E := by
    apply sup_le _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hr)
    rintro _ ⟨a,rfl⟩
    rw [hT]
    exact E.sum_mem fun i _ => E.smul_mem _ (hh i)
  refine ⟨{ PL := W, finite := ?_, contains := ?_, interpolate := ?_, facet_pairing := ?_ }⟩
  · dsimp [W]; infer_instance
  · exact (show Submodule.span ℝ {atom R} ≤ W from le_sup_right) (Submodule.subset_span (by simp : atom R ∈ ({atom R} : Set _)))
  · intro f
    let a (u : I) := eval f u.val
    refine ⟨T a, (show T.range ≤ W from le_sup_left) (show T a ∈ T.range from ⟨a,rfl⟩), ?_⟩
    intro u hu
    exact (hnodal a ⟨u,suppFacet hu⟩).symm
  · exact fun p hp => facetPairing p (hWE hp)

end AFPart2.Geometry
