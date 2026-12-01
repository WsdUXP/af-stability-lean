import AFStability.QuantitativeInduction
import AFPart2.StageFan
import AFPart2.StageWeights
import AFPart2.FaceDescent

noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages
variable {k : ℕ}

namespace PartI

/-- Equality §3.3, the translation and dimensionality mechanisms. -/
axiom expression_kernel (C : Refs k) (hc : Critical C) (r : V k)
    (hr : exactExpression C (eval r)) : inRadical (form C) r

/-- Equality §5.1, equation (5.2) integrated against a support function.
All arguments of the mixed area measure have compatible normal fans. -/
axiom convex_face_law (F : Fan k) (j : ℕ) (D : Refs k) (b : Fin k)
    (Rpoly : isPoly (F.R j)) (Rfull : direction (F.R j) = ⊤)
    (enumeration : Set.range (F.u j) = facetNormals (F.R j))
    (compatible : ∀ i, i ≠ b → refines (F.R j) (D i)) : ConvexFacetLaw F j D b

/-- Equality §§2.1, 5.1. Positivity, AF and Minkowski linearity are applied
to the honest projected exposed faces in the (n−1)-dimensional hyperplane. -/
axiom face_volume_laws (D : Refs k) (b : Fin k) (u : Dir (k+2)) :
  let A := facePair u (remainingRefs D b)
  (∀ X Y : Body (k+2), 0 ≤ A (atom X) (atom Y)) ∧
  (∀ X Y : Body (k+2), A (atom X) (atom X)*A (atom Y) (atom Y) ≤ A (atom X) (atom Y)^2) ∧
  (∀ X Y Z : Body (k+2), A (atom (X+Y)) (atom Z) =
    A (atom X) (atom Z) + A (atom Y) (atom Z)) ∧
  (∀ t : ℝ, 0 < t → ∀ X Z : Body (k+2), A (atom (t • X)) (atom Z) = t*A (atom X) (atom Z))

end PartI
namespace Quantitative

/-- On a given simple polytope containing zero in its interior, the fan
and all the data used in Lemma 7.5 are realized from body-level face volumes. -/
theorem patch_forms (D : Refs k) (i : Fin k) (R : Body (k+2))
    (hs : simple R) (halfspaces : FacetHalfspaces R) (core : 0 ∈ interior R.carrier)
    (compat : ∀ b, b ≠ i → refines R (D b)) :
    ∃ (F : Fan k), F.R 0 = R ∧
      Nonempty (FacetForms F 0 (Function.update D i R) D (D i)) := by
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp core)
  let G := realizedFanOfHalfspaces (fun _ => R) (fun _ => hs) (fun _ => halfspaces)
    (ρ/2) (half_pos hρ) (fun _ => (Metric.closedBall_subset_ball (by linarith)).trans hball)
  let F := G.F
  have ref : F.R 0 = R := G.reference 0
  have hpoly : isPoly (F.R 0) := ref ▸ hs.1
  have hfull : direction (F.R 0) = ⊤ := ref ▸ hs.2.1
  have law := PartI.convex_face_law F 0 D i hpoly hfull ((G.normals 0).trans (congrArg facetNormals ref.symm))
    (fun b hb => ref ▸ compat b hb)
  have laws (a : Fin (F.N 0)) := PartI.face_volume_laws D i (F.u 0 a)
  have desc a := face_desc_of_add_smul (F.u 0 a) (remainingRefs D i) (laws a).2.2.1 (laws a).2.2.2
  have ambient (X : Body (k+2)) (v w : V k) (h : eval v = eval w) (z : V k) :
      Q (Function.update D i X) v z = Q (Function.update D i X) w z := by
    have hh := PartI.zero_eval (Function.update D i X) (v-w) (by simp [h]) z
    simp only [map_sub,LinearMap.sub_apply,sub_eq_zero] at hh
    simp [Q,hh]
  have quad := faceQuadrature_of_convexFacetLaw 0 D i hpoly (G.generators 0) law
    (fun a => (laws a).1) ambient desc
  have H := facetFormsOfFaceVolumes 0 D i (D i) (G.generators 0) (G.pl 0) quad
    (fun a => (laws a).1) desc (fun a => (laws a).2.1)
  have id : Function.update D i (D i) = D := Function.update_eq_self _ _
  rw [ref,id] at H
  exact ⟨F,ref,⟨H⟩⟩

end Quantitative
end AFStability
