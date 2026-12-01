import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Volume distortion behind the chart-weight formula.  After removing the
intrinsic facet plane, the inverse of projection of a transverse face is
the graph of the functional `y ↦ -⟪y,x₀⟫`, with unit graph direction `v`.
The square of its Euclidean area factor is the determinant of its Gram matrix. -/
noncomputable section
namespace AFStability.Graph
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The area factor for the graph lift of an orthonormal frame. -/
theorem det_tilted_gram (b : ι → E) (hb : Orthonormal ℝ b) (v : E)
    (hv : ‖v‖ = 1) (hvperp : ∀ i, inner ℝ (b i) v = 0) (coord : ι → ℝ) :
    (Matrix.gram ℝ (fun i => b i - coord i • v)).det = 1+∑ i,coord i^2 := by
  have h : Matrix.gram ℝ (fun i => b i - coord i • v) =
      1 + Matrix.replicateCol Unit coord * Matrix.replicateRow Unit coord := by
    ext i j
    have hi := (orthonormal_iff_ite.mp hb) i j
    have hvi : inner ℝ v (b j) = 0 := (real_inner_comm _ _).trans (hvperp j)
    simp [Matrix.gram_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hvperp,hvi,hv,hi,Matrix.one_apply,Matrix.mul_apply,
      Matrix.replicateCol,Matrix.replicateRow,mul_comm]
  rw [h,Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,pow_two]

/-- For graph slope `x₀` in the transverse face plane, its area factor is
exactly `√(1+‖x₀‖²)`, also in the zero-dimensional case. -/
theorem projected_face_jacobian (S : Submodule ℝ E) (b : OrthonormalBasis ι ℝ S)
    (x₀ : S) (v : E) (hv : ‖v‖ = 1) (hperp : v ∈ Sᗮ) :
    Real.sqrt (Matrix.gram ℝ (fun i => (b i : E) - (inner ℝ (b i) x₀) • v)).det =
      Real.sqrt (1 + ‖x₀‖ ^ 2) := by
  have hb : Orthonormal ℝ (fun i => (b i : E)) := b.orthonormal
  have he := det_tilted_gram (fun i => (b i : E)) hb v hv
    (fun i => (Submodule.mem_orthogonal S v).mp hperp _ (b i).property) (fun i => inner ℝ (b i) x₀)
  rw [he]
  congr 2
  simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right x₀

end AFStability.Graph
