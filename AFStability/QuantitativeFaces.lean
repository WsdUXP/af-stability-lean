import AFStability.QuantitativeProjection
import AFPart2.FacetQuadrature

noncomputable section
namespace AFStability.Quantitative
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages
variable {k : ℕ}

/-- The atomic input for the penalized projection is obtained by polarizing
the face-volume representation, including vanishing at zero-weight normals. -/
def facetFormsOfFaceVolumes {F : Fan k} (j : ℕ) (D : Refs k) (b : Fin k)
    (P : Body (k+2)) (G : NormalConeGenerators (F.R j))
    (pl : ∀ v, PL (F.R j) (eval (F.L j v))) (q : FaceQuadrature F j D b)
    (pos : ∀ i (X Y : Body (k+2)), 0 ≤ facePair (F.u j i) (remainingRefs D b) (atom X) (atom Y))
    (desc : ∀ i v w, eval v = eval w → ∀ z, facePair (F.u j i) (remainingRefs D b) v z =
      facePair (F.u j i) (remainingRefs D b) w z)
    (af : ∀ i (X Y : Body (k+2)), let A := facePair (F.u j i) (remainingRefs D b)
      A (atom X) (atom X)*A (atom Y) (atom Y) ≤ A (atom X) (atom Y)^2) :
    FacetForms F j (Function.update D b (F.R j)) (Function.update D b P) P := by
  let R := F.R j
  let A i := facePair (F.u j i) (remainingRefs D b)
  let r := atom R
  let C := Function.update D b R
  have hr : PL R (supportFn R) := supportFn_PL_of_refines (refines_refl _)
  have hc : PL R (eval r) := by simpa [r] using hr
  have mixed v i : Q C (F.L j v) (F.L j (Pi.single i 1)) = A i (F.L j v) r := by
    rw [Q_symm C]
    exact (q.atom R hr (F.L j v) (pl v) i).trans (facePair_symm _ _ _ _)
  have ff v i := faceEstimates (F.u j i) (remainingRefs D b) R 0 (ε:=1) zero_lt_one
    (F.L j v) (pos i) (desc i) (twoSidedPL G (F.L j v) (pl v)) (af i)
  refine ⟨fun i => A i r r, fun i => pos i R R,
    fun v i => A i (F.L j v) (F.L j v),?_,?_,?_,?_,?_,?_⟩
  · intro v i h
    change _ ≤ Q C (F.L j v) (F.L j (Pi.single i 1))^2
    rw [mixed]
    simpa only [one_smul,zero_add] using (ff v i).2.1 (by simpa only [one_smul,zero_add] using h)
  · intro v i h
    exact (ff v i).2.2 (by simpa only [one_smul,zero_add] using h)
  · intro v
    exact (q R _ _ (pl v) (pl v)).symm
  · intro v
    exact (q P _ _ (pl v) (pl v)).symm
  · intro x
    simpa only [mul_comm (F.ev j x _)] using q.test R hr r hc x
  · intro x v
    rw [q.test R hr _ (pl v),q.test R hr _ (pl v)]
    have hh : F.ev j (F.L j (F.ev j x)) = F.ev j x := funext (F.interpolates j _)
    rw [hh]

end AFStability.Quantitative
