import AFStability.GraphEquatorialIntervals

/-! The finite equatorial arcs and their exact coefficient functions are
fixed before a replacement measure is chosen. Their arclength measure and
angular energy consequently agree for any two replacements with matching
intrinsic moments. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k d : ℕ}

structure EquatorialSubdivision (C : Refs k) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) where
  planes : Finset (Submodule ℝ (Space (k+2)))
  rank : ∀ P ∈ planes, Module.finrank ℝ P = 2
  equatorial : ∀ P ∈ planes, P ≤ (blockSpace C a.val)ᗮ
  vertices : PolytopeVertices (fun i : Outside a.val => C i.val)
  marks : Finset (Dir (k+2))
  complete : ∀ (u v : Dir (k+2)), u.val ∈ (blockSpace C a.val)ᗮ →
    v.val ∈ (blockSpace C a.val)ᗮ → outsideFaces a u = outsideFaces a v →
    Module.finrank ℝ (twoNormalPlane u v) = 2 → ∀ A : Body d,
    projectedEdgeVolume (twoNormalPlane u v)
      (fun j => exposedBody (intrinsicReplacement C a e A j) u) ≠ 0 → twoNormalPlane u v ∈ planes

def equatorialSubdivision {C : Refs k} (a : MaxBlock C) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (hp : ∀ i ∉ a.val, isPoly (C i)) (U : Finset (Dir (k+2))) : EquatorialSubdivision C a e :=
  let H := finite_equatorial_carriers a e hp
  ⟨H.choose,fun P h => (H.choose_spec.1 P h).1,fun P h => (H.choose_spec.1 P h).2,
    verticesOfPoly (fun i : Outside a.val => C i.val) (fun i => hp _ i.property),U,H.choose_spec.2⟩

namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)

def frame (P : H.planes) (b : Bool) : CircleFrame P.val :=
  let F := circleFrame P.val (H.rank _ P.property)
  if b then F else F.reverse

abbrev Edge := (P : H.planes) × (b : Bool) × ↥((H.frame P b).angularIntervals H.vertices H.marks)

def left (i : H.Edge) := i.2.2.val.1
def right (i : H.Edge) := i.2.2.val.2
def arcp (i : H.Edge) := (H.frame i.1 i.2.1).spherical
def midpoint (i : H.Edge) := (H.left i+H.right i)/2

theorem interval_pos (i : H.Edge) : H.left i < H.right i := (Finset.mem_filter.mp i.2.2.property).2.1
theorem midpoint_inside (i : H.Edge) : H.midpoint i ∈ Ioo (H.left i) (H.right i) := by
  dsimp only [midpoint,mem_Ioo]; obtain hp := H.interval_pos i; constructor <;> linarith

theorem arc_mem_equator (i : H.Edge) (s : ℝ) : (H.arcp i s).val ∈ (blockSpace C a.val)ᗮ :=
  H.equatorial _ i.1.property ((H.frame i.1 i.2.1).spherical_mem s)

def coefficientAt (A : Body d) (i : H.Edge) (s : ℝ) : ℝ :=
  projectedEdgeVolume i.1.val (fun j => exposedBody (intrinsicReplacement C a e A j) (H.arcp i s)) / (k+1:ℝ)

def coefficient (A : Body d) (i : H.Edge) := H.coefficientAt A i (H.midpoint i)

/-- The weight on every interior point of every arc is the intrinsic
moment of the same continuous function assigned to that arc. -/
theorem densities (hc : Critical C) :
    ∃ g : H.Edge → C(Dir d,ℝ), ∀ (A : Body d), direction A = ⊤ → ∀ ξ : Area d, IsSurfaceArea A ξ →
      ∀ (i : H.Edge) (s : ℝ), s ∈ Ioo (H.left i) (H.right i) → H.coefficientAt A i s = moment ξ (g i) := by
  classical
  choose g hg using fun i : H.Edge => equatorial_edge_moment hc a e (H.arcp i (H.midpoint i)) i.1.val (H.rank _ i.1.property)
  refine ⟨g,fun A hA ξ hξ i s hs => hg i _ (H.arc_mem_equator i s) ?_ A hA ξ hξ⟩
  intro j hj
  exact (H.frame i.1 i.2.1).exposed_constant H.vertices H.marks i.2.2.property _ _ hs
    (H.midpoint_inside i) (⟨j,hj⟩ : Outside a.val)

def arclength (A : Body d) : Measure (Dir (k+2)) :=
  ∑ i : H.Edge, ENNReal.ofReal (H.coefficient A i) •
    Measure.map (H.arcp i) (volume.restrict (Ioc (H.left i) (H.right i)))

def angularEnergy (A : Body d) (z : Virtual (k+2)) : ℝ :=
  ∑ i : H.Edge, H.coefficient A i * ∫ s in H.left i..H.right i,
    deriv (fun t => eval z (H.arcp i t)) s ^ 2 - eval z (H.arcp i s) ^ 2

/-- Both sides of the equatorial trace estimate use these same coefficients.
Matching this one finite list transports the entire measure and the
equatorial energy of every virtual body at once. -/
theorem matching (hc : Critical C) :
    ∃ (m : ℕ) (g : Fin m → C(Dir d,ℝ)), ∀ (A B : Body d), direction A = ⊤ → direction B = ⊤ →
      ∀ ξ η : Area d, IsSurfaceArea A ξ → IsSurfaceArea B η →
      (∀ j, moment ξ (g j) = moment η (g j)) →
      H.arclength A = H.arclength B ∧ ∀ z, H.angularEnergy A z = H.angularEnergy B z := by
  classical
  obtain ⟨g,hg⟩ := H.densities hc
  let N := Fintype.equivFin H.Edge
  refine ⟨Fintype.card H.Edge,fun j => g (N.symm j),?_⟩
  intro A B hA hB ξ η hξ hη same
  have coeff : H.coefficient A = H.coefficient B := by
    funext j
    have eq : moment ξ (g j) = moment η (g j) := by simpa [N] using same (N j)
    exact (hg A hA ξ hξ j _ (H.midpoint_inside j)).trans (eq.trans (hg B hB η hη j _ (H.midpoint_inside j)).symm)
  exact ⟨by unfold arclength; rw [coeff],fun z => by unfold angularEnergy; rw [coeff]⟩

end EquatorialSubdivision
end AFStability.Graph
