import AFStability.PartI
import AFPart2.FaceEstimates

/-! The ordinary polytopal mixed-area measure, as stated in Equality Part I.
The Euclidean space may be a facet hyperplane. Each projected exposed-face
set below is the exposed face translated into its parallel linear hyperplane. -/
noncomputable section
namespace AFStability.PartI
open AFPart2.Geometry Set MeasureTheory

abbrev UnitNormal (V : Type*) [NormedAddCommGroup V] := ↥(Metric.sphere (0 : V) 1)

def normalSupport {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : ConvexBody V) (u : UnitNormal V) : ℝ := sSup ((fun x => inner ℝ x u.val) '' K.carrier)

def flatFace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V) (u : UnitNormal V) : Set (↥((ℝ ∙ u.val)ᗮ)) :=
  ((ℝ ∙ u.val)ᗮ).orthogonalProjection '' {x | x ∈ K.carrier ∧ inner ℝ x u.val = normalSupport K u}

/-- Equality §2.1 (2.2), and §5.1, the finite polytopal support and the
individual exposed-face atom (5.2). The number of arguments is one less
than the dimension. The finite hulls may be lower-dimensional. -/
axiom polyhedral_area {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {r : ℕ} (hr : 0 < r)
    (dimension : Module.finrank ℝ V = r+1) (K : Fin r → ConvexBody V)
    (poly : ∀ i, ∃ s : Finset V, (K i).carrier = convexHull ℝ (s : Set V)) :
    ∃ σ : FiniteMeasure (UnitNormal V),
      (∀ Y : ConvexBody V, (∫ u, normalSupport Y u ∂(σ : Measure (UnitNormal V))) =
        (r+1:ℝ) * polarization volume (Y.carrier :: List.ofFn (fun i => (K i).carrier))) ∧
      (σ : Measure (UnitNormal V)).support.Finite ∧
      (∀ u, (σ : Measure (UnitNormal V)).real {u} = polarization volume (List.ofFn (fun i => flatFace (K i) u)))

end AFStability.PartI
