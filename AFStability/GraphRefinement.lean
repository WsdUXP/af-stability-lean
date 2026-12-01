import AFStability.GraphDensity

/-! Subdivision of the one-dimensional spherical arcs. A refinement can add
arcs of weight zero and may subdivide a positive arc arbitrarily many
times. Only lengths, directions and weights occur in the refinement data. -/
noncomputable section
open AFPart2.Geometry Filter Set MeasureTheory
namespace AFStability.Graph
variable {k n : ℕ} {E V T : Type*}

structure Directions (n : ℕ) (E : Type*) where
  start : E → Space n
  tangent : E → Space n
  unitStart : ∀ e, ‖start e‖ = 1
  unitTangent : ∀ e, ‖tangent e‖ = 1
  orthogonal : ∀ e, inner ℝ (start e) (tangent e) = 0
  len : E → ℝ
  lengthPos : ∀ e, 0 < len e
  weight : E → ℝ

namespace Directions
variable (A : Directions n E)

def arc (e : E) := circle (A.start e) (A.tangent e)
def integrand (f : Virtual n) (X : Body n) (e : E) : ℝ → ℝ :=
  let z := fun s => homogeneousEval f (A.arc e s)
  let h := fun s => homogeneousSupport X (A.arc e s)
  fun s => z s * h s - deriv z s * deriv h s

theorem intervalIntegrable_integrand (f : Virtual n) (X : Body n) (e : E) (l r : ℝ) :
    IntervalIntegrable (A.integrand f X e) volume l r := by
  let z := fun s => homogeneousEval f (A.arc e s)
  let h := fun s => homogeneousSupport X (A.arc e s)
  obtain ⟨K,hz⟩ := virtual_circle_lipschitz f (A.start e) (A.tangent e)
  obtain ⟨L,hL⟩ := virtual_circle_lipschitz (atom X) (A.start e) (A.tangent e)
  have lh : LipschitzWith L h := by simpa [h,arc,homogeneousEval,atom,Finsupp.linearCombination_single] using hL
  have lz : LipschitzWith K z := hz
  change IntervalIntegrable (fun s => z s * h s - deriv z s * deriv h s) _ _ _
  apply ((lz.continuous.mul lh.continuous).intervalIntegrable _ _).sub
  apply (intervalIntegrable_const (c := (K : ℝ)*L)).mono_fun' ((measurable_deriv z).mul (measurable_deriv h)).aestronglyMeasurable
  filter_upwards with s
  rw [norm_mul]
  exact mul_le_mul (norm_deriv_le_of_lipschitz lz) (norm_deriv_le_of_lipschitz lh) (norm_nonneg _) K.coe_nonneg

def pairing [Fintype E] (f : Virtual n) (X : Body n) : ℝ :=
  ∑ e, A.weight e * ∫ s in (0:ℝ)..A.len e, A.integrand f X e s

/-- Subdivision consists solely of arc geometry. Extra arcs of zero weight
are common when taking a common refinement with the fan of a test body. -/
structure Refines (B : Directions n T) where
  count : E → ℕ
  cut : E → ℕ → ℝ
  initial : ∀ e, cut e 0 = 0
  last : ∀ e, cut e (count e) = A.len e
  edge : ((e : E) × Fin (count e)) ↪ T
  newZero : ∀ t, t ∉ Set.range edge → B.weight t = 0
  weights : ∀ e i, B.weight (edge ⟨e,i⟩) = A.weight e
  lengths : ∀ e i, B.len (edge ⟨e,i⟩) = cut e (i.val+1) - cut e i.val
  orientedArc : ∀ e i s, B.arc (edge ⟨e,i⟩) s = A.arc e (s + cut e i.val)

/-- The entire bilinear angular integral is invariant under a geometric
subdivision, including for nonsmooth virtual support functions. -/
theorem Refines.pairing_eq [Fintype E] [Fintype T] {B : Directions n T}
    (H : A.Refines B) (f : Virtual n) (X : Body n) : B.pairing f X = A.pairing f X := by
  classical
  let I (e : E) (i : ℕ) := ∫ t in H.cut e i..H.cut e (i+1), A.integrand f X e t
  have item (e : E) (i : Fin (H.count e)) :
      (∫ t in (0:ℝ)..B.len (H.edge ⟨e,i⟩), B.integrand f X (H.edge ⟨e,i⟩) t) = I e i.val := by
    let d := H.cut e i.val
    let z := fun s => homogeneousEval f (A.arc e s)
    let h := fun s => homogeneousSupport X (A.arc e s)
    have ez : (fun s => homogeneousEval f (B.arc (H.edge ⟨e,i⟩) s)) = fun s => z (s+d) :=
      funext fun s => congrArg (homogeneousEval f) (H.orientedArc e i s)
    have eh : (fun s => homogeneousSupport X (B.arc (H.edge ⟨e,i⟩) s)) = fun s => h (s+d) :=
      funext fun s => congrArg (homogeneousSupport X) (H.orientedArc e i s)
    have hs (t : ℝ) : B.integrand f X (H.edge ⟨e,i⟩) t = A.integrand f X e (t+d) := by
      change _ * _ - deriv _ t * deriv _ t = z (t+d) * h (t+d) - deriv z (t+d) * deriv h (t+d)
      rw [ez,eh,deriv_comp_add_const,deriv_comp_add_const]
    simp only [hs]
    rw [intervalIntegral.integral_comp_add_right,H.lengths]
    simp [I,d]
  let g (t : T) := B.weight t * ∫ s in (0:ℝ)..B.len t, B.integrand f X t s
  have used := Fintype.sum_of_injective H.edge H.edge.injective
    (fun p => A.weight p.1 * I p.1 p.2.val) g (fun t ht => by simp [g,H.newZero t ht])
    (fun p => by rcases p with ⟨e,i⟩; simp [g,item,H.weights])
  change (∑ t, g t) = _
  rw [← used,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ i : Fin (H.count e), A.weight e * I e i.val) = _
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (I e)]
  congr 1
  have h := @intervalIntegral.sum_integral_adjacent_intervals ℝ _ _ (A.integrand f X e) volume
    (H.cut e) (H.count e) (fun i _ => A.intervalIntegrable_integrand f X e _ _)
  simpa only [H.initial,H.last,I] using h

end Directions
namespace SphericalFan
variable {D : Refs k} {X : Body (k+2)} [Fintype T] [DecidableEq V]
def directions (G : SphericalFan D X V T) : Directions (k+2) T where
  start e := (G.normal (G.src e)).val
  tangent e := (G.tangent (G.src e) (.inl e)).val.val
  unitStart e := by simp
  unitTangent e := by change ‖(G.tangent (G.src e) (.inl e)).val‖ = 1; simp
  orthogonal e := by
    let u := G.normal (G.src e)
    let a := G.tangent (G.src e) (.inl e)
    exact (Submodule.mem_orthogonal (ℝ ∙ u.val) a.val.val).mp a.val.property u.val (Submodule.mem_span_singleton_self _)
  len := G.length
  lengthPos := G.posLength
  weight := G.weight
end SphericalFan
end AFStability.Graph
