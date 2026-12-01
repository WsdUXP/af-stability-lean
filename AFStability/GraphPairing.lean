import AFStability.GraphRefinement
import AFStability.GraphSupportLimits
import AFStability.GraphMixedLimit

/-! The mixed spherical pairing for arbitrary virtual bodies on a finite
set of great-circle arcs. The only fan input describes the classical
polytopal normal-fan refinements, their ordinary face volumes, and geometry
of their intervals. No assumption here is a graph energy formula. -/
noncomputable section
open AFPart2.Geometry Filter Set MeasureTheory
open scoped Topology
namespace AFStability.Graph
variable {k n : ℕ} {E : Type*} [Fintype E]
namespace Directions

/-- On each test polytope, take the common normal fan, a mixed area measure
with its classical face atoms, and a geometric subdivision of the fixed
weighted arcs. Zero-weight arcs in a common refinement are permitted. -/
def PolyhedralRefinements (A : Directions (k+2) E) (D : Refs k) : Prop :=
  ∀ X : Body (k+2), isPoly X → ∃ (m l : ℕ) (G : SphericalFan D X (Fin m) (Fin l))
    (μ : Area (k+2)), IsArea D X μ ∧ PolytopeAtomFormula D X μ ∧ supp μ ⊆ Set.range G.normal ∧
      Nonempty (A.Refines G.directions)

variable (A : Directions (k+2) E) (D : Refs k)

theorem pairing_polytope (realized : A.PolyhedralRefinements D) (f : Virtual (k+2))
    (X : Body (k+2)) (hX : isPoly X) :
    (k+1:ℝ)*((k+2:ℝ)*form D f (atom X)) = A.pairing f X := by
  obtain ⟨_,_,G,μ,hμ,ha,hs,⟨H⟩⟩ := realized X hX
  exact (G.mixedVolume_pairing hX μ hμ ha hs f).trans (H.pairing_eq A f X)

/-- Passage from arbitrary polytopal refinements to a fixed spherical
graph and any genuine convex body, including a lower-dimensional one. -/
theorem pairing_body (realized : A.PolyhedralRefinements D)
    (areas : ∀ Y : Body (k+2), ∃ μ, IsArea D Y μ) (f : Virtual (k+2)) (X : Body (k+2)) :
    (k+1:ℝ)*((k+2:ℝ)*form D f (atom X)) = A.pairing f X := by
  classical
  let ε (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP inside approx using fun j => inscribed_support_approximation X (ε j) (by dsimp [ε]; positivity)
  obtain ⟨q,_,hmax⟩ := X.isCompact'.exists_isMaxOn X.nonempty' continuous_norm.continuousOn
  let R := ‖q‖₊
  have bound (j : ℕ) (p : Space (k+2)) (hp : p ∈ (P j).carrier) : ‖p‖ ≤ (R:ℝ) := hmax (inside j hp)
  have sp (u : Dir (k+2)) : Tendsto (fun j => supportFn (P j) u) atTop (𝓝 (supportFn X u)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun j => dist_nonneg) (fun j => approx j u) he
  have val (j : ℕ) (u : Dir (k+2)) : |supportFn (P j) u| ≤ R := by
    obtain ⟨p,hp,hm⟩ := exists_supportPoint (P j) u
    rw [← hm]
    simpa using (abs_real_inner_le_norm p u.val).trans (mul_le_mul_of_nonneg_right (bound j p hp) (norm_nonneg _))
  have mixed := (mixedVolume_support_limit D areas P X R val sp f).const_mul (k+1:ℝ)
  have edge (e : E) : Tendsto (fun j => ∫ t in (0:ℝ)..A.len e, A.integrand f (P j) e t)
       atTop (𝓝 (∫ t in (0:ℝ)..A.len e, A.integrand f X e t)) := by
    obtain ⟨K,hz⟩ := virtual_circle_lipschitz f (A.start e) (A.tangent e)
    have ulim (s : ℝ) := sp ⟨A.arc e s,by simpa using circle_norm _ _ (A.unitStart e) (A.unitTangent e) (A.orthogonal e) s⟩
    exact angular_pairing_limit P X _ _ (A.unitStart e) (A.unitTangent e) (A.orthogonal e)
      R bound ulim _ K hz 0 (A.len e)
  have energy : Tendsto (fun j => A.pairing f (P j)) atTop (𝓝 (A.pairing f X)) :=
    tendsto_finset_sum Finset.univ fun e _ => (edge e).const_mul _
  have eq (j : ℕ) := A.pairing_polytope D realized f (P j) (hP j)
  exact tendsto_nhds_unique (mixed.congr (fun j => eq j)) energy

/-- The factor on the left is n(n−1), for the convention used by the
ordinary ambient and intrinsic mixed-area measures. -/
theorem mixedVolume_pairing (realized : A.PolyhedralRefinements D)
    (areas : ∀ Y : Body (k+2), ∃ μ, IsArea D Y μ) (f g : Virtual (k+2)) :
    (k+1:ℝ)*((k+2:ℝ)*form D f g) = ∑ e, A.weight e *
      (let z := fun t => homogeneousEval f (A.arc e t)
       let y := fun t => homogeneousEval g (A.arc e t)
       ∫ t in (0:ℝ)..A.len e, z t * y t - deriv z t * deriv y t) := by
  obtain ⟨K,L,heq⟩ := eval_is_difference g
  have he : eval g = eval (atom K-atom L) := by simpa only [map_sub,eval_atom] using heq
  rw [form_congr_eval D areas f g (atom K-atom L) he,map_sub,mul_sub,mul_sub,
    A.pairing_body D realized areas f K,A.pairing_body D realized areas f L]
  unfold pairing
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← mul_sub]
  congr 1
  let z := fun t => homogeneousEval f (A.arc e t)
  let y := fun t => homogeneousEval g (A.arc e t)
  let h (X : Body (k+2)) (t : ℝ) := homogeneousSupport X (A.arc e t)
  have diff (X : Body (k+2)) : ∀ᵐ t ∂volume, DifferentiableAt ℝ (h X) t := by
    obtain ⟨M,hM⟩ := virtual_circle_lipschitz (atom X) (A.start e) (A.tangent e)
    have H : LipschitzWith M (h X) := by
      simpa only [h,arc,homogeneousEval,atom,Finsupp.linearCombination_single,one_smul] using hM
    exact H.ae_differentiableAt
  have ey : y = fun t => h K t - h L t := by
    funext t
    let u : Dir (k+2) := ⟨A.arc e t,by simpa using circle_norm _ _ (A.unitStart e) (A.unitTangent e) (A.orthogonal e) t⟩
    exact (homogeneousEval_dir g u).trans (congrFun heq u)
  rw [← intervalIntegral.integral_sub (A.intervalIntegrable_integrand f K e _ _) (A.intervalIntegrable_integrand f L e _ _)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [diff K,diff L] with t dk dl
  intro _
  change (z t * h K t - deriv z t * deriv (h K) t) - (z t * h L t - deriv z t * deriv (h L) t) =
    z t * y t - deriv z t * deriv y t
  have dd : deriv (fun s => h K s - h L s) t = deriv (h K) t - deriv (h L) t :=
    (dk.hasDerivAt.sub dl.hasDerivAt).deriv
  rw [ey,dd]
  ring

end Directions
end AFStability.Graph
