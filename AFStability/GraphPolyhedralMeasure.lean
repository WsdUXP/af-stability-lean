import AFStability.GraphSphericalOperator
import AFPart2.StageWeights

/-! Spherical mixed-volume pairing, derived from the ordinary Part I
mixed-area laws for polytopal faces. The fan input describes a refinement
adapted to the test polytope, with its vertex-normal directions, arcs, and
the lower-dimensional polytopal face measures at each vertex. -/
noncomputable section
open AFPart2.Geometry Filter MeasureTheory Set
namespace AFStability.Graph
variable {k : ℕ} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The local representation condition in the record is the ordinary mixed
area representation in the lower-dimensional hyperplane. Its atomic
locations are the outgoing arc tangents and its masses are the face weights. -/
structure SphericalFan (D : Refs k) (X : Body (k+2)) (V E : Type*) [Fintype E] [DecidableEq V] where
  normal : V → Dir (k+2)
  distinct : Function.Injective normal
  src : E → V
  dst : E → V
  tangent : (v : V) → E ⊕ E → TangentDir (normal v)
  length : E → ℝ
  posLength : ∀ e, 0 < length e
  weight : E → ℝ
  nonneg : ∀ e, 0 ≤ weight e
  finish : ∀ e, (normal (dst e)).val = circle (normal (src e)).val (tangent (src e) (.inl e)).val.val (length e)
  backward : ∀ e, (tangent (dst e) (.inr e)).val.val = Real.sin (length e) • (normal (src e)).val -
    Real.cos (length e) • (tangent (src e) (.inl e)).val.val
  supportPoint : ∀ e, ∃ p : Space (k+2), ∀ s ∈ Icc 0 (length e),
    homogeneousSupport X (circle (normal (src e)).val (tangent (src e) (.inl e)).val.val s) =
      inner ℝ p (circle (normal (src e)).val (tangent (src e) (.inl e)).val.val s)
  localArea : ∀ v, TangentAreaRep D (normal v) (∑ h : E ⊕ E,
    ENNReal.ofReal (if Sum.elim src dst h = v then weight (Sum.elim id id h) else 0) • Measure.dirac (tangent v h))

namespace SphericalFan
variable {D : Refs k} {X : Body (k+2)} (G : SphericalFan D X V E)

def arc (e : E) (s : ℝ) := circle (G.normal (G.src e)).val (G.tangent (G.src e) (.inl e)).val.val s

def pairOnArc (f : Virtual (k+2)) (e : E) : ℝ :=
  let z := fun s => homogeneousEval f (G.arc e s)
  let h := fun s => homogeneousSupport X (G.arc e s)
  ∫ s in (0:ℝ)..G.length e, z s * h s - deriv z s * deriv h s

/-- Finite spherical graph pairing for every virtual first argument and
an arbitrary polytopal second argument adapted to the refinement. -/
theorem mixedVolume_pairing (hX : isPoly X) (μ : Area (k+2)) (area : IsArea D X μ)
    (atoms : PolytopeAtomFormula D X μ) (covered : supp μ ⊆ Set.range G.normal) (f : Virtual (k+2)) :
    (k+1 : ℝ)*((k+2 : ℝ)*form D f (atom X)) = ∑ e, G.weight e * G.pairOnArc f e := by
  classical
  let vertex : E ⊕ E → V := Sum.elim G.src G.dst
  let w (h : E ⊕ E) := G.weight (Sum.elim id id h)
  let slope (v : V) (h : E ⊕ E) := outgoingSlope X (G.normal v) (G.tangent v h)
  let val (v : V) := eval f (G.normal v)
  have mass (v : V) : (k+1 : ℝ) * (μ : Measure (Dir (k+2))).real {G.normal v} =
      ∑ h, (if vertex h = v then w h else 0) * slope v h := by
    apply finite_slope_atom D X hX μ atoms _ (G.tangent v) (fun h => if vertex h = v then w h else 0)
    · intro h
      split <;> first | exact G.nonneg _ | exact le_rfl
    · exact G.localArea v
  have actual := (virtual_area_representation D X μ area f).symm.trans
    (Stages.integral_finite_normals G.normal G.distinct μ covered (eval f))
  have edge (e : E) : G.pairOnArc f e = val (G.src e)*slope (G.src e) (.inl e) +
      val (G.dst e)*slope (G.dst e) (.inr e) := by
    obtain ⟨p,hp⟩ := G.supportPoint e
    exact polyhedral_arc_pairing _ _ _ _ _ (G.posLength e) (G.finish e) (G.backward e) X p hp f
  calc
    _ = ∑ v, val v * ((k+1 : ℝ)*(μ : Measure (Dir (k+2))).real {G.normal v}) := by
      rw [show (k+2 : ℝ)*form D f (atom X) = _ from by simpa using actual,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [val]
      ring
    _ = ∑ v, ∑ h, val v * ((if vertex h = v then w h else 0) * slope v h) := by simp only [mass,Finset.mul_sum]
    _ = ∑ h, val (vertex h) * (w h * slope (vertex h) h) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      classical
      simp [ite_mul,mul_ite]
    _ = _ := by
      simp only [Fintype.sum_sum_type,vertex,w,Sum.elim_inl,Sum.elim_inr,id_eq,edge,mul_add,Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

end SphericalFan
end AFStability.Graph
