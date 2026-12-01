import AFStability.GraphFaceSlopes
import AFPart2.SectionFour

/-! From the ordinary Part I exposed-face atom identity and the mixed-area
representation in `uᗮ` to the graph operator at that vertex. Neither
hypothesis refers to an angular derivative or a graph Dirichlet form. -/
noncomputable section
open Filter MeasureTheory AFPart2.Geometry Set
namespace AFStability.Graph
variable {k n : ℕ}

abbrev TangentDir (u : Dir n) := ↥(Metric.sphere (0 : faceSpace u) 1)

def faceSupport {u : Dir n} (Y : ConvexBody (faceSpace u)) (a : TangentDir u) : ℝ :=
  sSup ((fun y : faceSpace u => inner ℝ y a.val) '' Y.carrier)

def tangentMixedVolume (C : Refs k) (u : Dir (k+2)) (Y : ConvexBody (faceSpace u)) : ℝ :=
  polarization volume (Y.carrier :: List.ofFn (fun i => (projectedFace (C i) u).carrier))

/-- The lower-dimensional mixed-area representation for the projected
reference faces, tested on ordinary compact convex bodies. -/
def TangentAreaRep (C : Refs k) (u : Dir (k+2)) (σ : Measure (TangentDir u)) : Prop :=
  ∀ Y : ConvexBody (faceSpace u), ∫ a, faceSupport Y a ∂σ = (k+1 : ℝ) * tangentMixedVolume C u Y

/-- Part I's ordinary mixed area atom formula for the indicated polytopes. -/
def PolytopeAtomFormula (C : Refs k) (X : Body (k+2)) (μ : Area (k+2)) : Prop :=
  ∀ u, (μ : Measure (Dir (k+2))).real {u} = tangentMixedVolume C u (projectedFace X u)

def outgoingSlope (X : Body n) (u : Dir n) (a : TangentDir u) : ℝ :=
  derivWithin (fun t => homogeneousSupport X (circle u.val a.val.val t)) (Ici 0) 0

/-- Local spherical fan formula: the atom of `S_{X,C}` is the integral
of the true outgoing angular slopes of `h_X` against the true mixed-area
measure of the projected faces, with its dimension factor explicit. -/
theorem atom_eq_tangent_slopes (C : Refs k) (X : Body (k+2)) (hX : isPoly X)
    (μ : Area (k+2)) (atoms : PolytopeAtomFormula C X μ) (u : Dir (k+2))
    (σ : Measure (TangentDir u)) (area : TangentAreaRep C u σ) :
    (k+1 : ℝ) * (μ : Measure (Dir (k+2))).real {u} = ∫ a, outgoingSlope X u a ∂σ := by
  rw [atoms,← area]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro a
  exact ((hasDerivWithinAt_exposed_face X hX u a.val).derivWithin (uniqueDiffOn_Ici _ _ (by simp))).symm

/-- Classical polytopal face measures have finitely many convex-body atoms.
When represented by their actual directions and masses this gives a finite
sum of outgoing slopes with zero-weight directions allowed. -/
theorem finite_slope_atom {ι : Type*} [Fintype ι] (C : Refs k) (X : Body (k+2)) (hX : isPoly X)
    (μ : Area (k+2)) (atoms : PolytopeAtomFormula C X μ) (u : Dir (k+2))
    (a : ι → TangentDir u) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (rep : TangentAreaRep C u (∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i))) :
    (k+1 : ℝ) * (μ : Measure (Dir (k+2))).real {u} = ∑ i, w i * outgoingSlope X u (a i) := by
  rw [atom_eq_tangent_slopes C X hX μ atoms u _ rep,integral_finset_sum_measure]
  · simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw _),smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- For fixed polytopal reference faces, centering gives the Kirchhoff
condition. It follows already by testing their ordinary mixed-area
representation on points and applying translation invariance. -/
theorem kirchhoff_of_face_centered {ι : Type*} [Fintype ι] (u : Dir n)
    (a : ι → TangentDir u) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (centered : ∀ x : faceSpace u, ∫ b : TangentDir u, inner ℝ x b.val ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)) = 0) :
    ∑ i, w i • (a i).val = (0 : faceSpace u) := by
  have h (x : faceSpace u) : inner ℝ x (∑ i, w i • (a i).val) = 0 := by
    have hs := inner_sum (𝕜 := ℝ) (E := faceSpace u) Finset.univ (fun i => w i • (a i).val) x
    refine hs.trans ((Finset.sum_congr rfl fun i _ => real_inner_smul_right (F := faceSpace u) x (a i).val (w i)).trans ?_)
    have H := centered x
    rw [integral_finset_sum_measure] at H
    · simpa only [integral_smul_measure,integral_dirac,
        ENNReal.toReal_ofReal (hw _),smul_eq_mul] using H
    · intro i _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact inner_self_eq_zero.mp (h _)

end AFStability.Graph
