import AFStability.GraphNetworkFootprints
import AFStability.GraphArcClassification
import AFStability.GraphChartMass
import AFStability.GraphEquatorialBound
import AFStability.OneBlockVariation
import AFStability.GraphMeasuredNetwork

/-! A finite affine network over each intrinsic atom produces actual
spherical fibers, bounded projected endpoints, and the mixed-volume
coefficient in the chart-mass estimate. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {n k d : ℕ}

structure AffineFiberNetworks (E : Submodule ℝ (Space n)) (atoms : Finset (Dir n)) where
  V : atoms → Type
  S : atoms → Type
  R : atoms → Type
  finiteV : ∀ i,Fintype (V i)
  finiteS : ∀ i,Fintype (S i)
  finiteR : ∀ i,Fintype (R i)
  net : ∀ i, ChartNetwork n (V i) (S i) (R i)
  inside : ∀ i ∈ atoms, i.val ∈ E
  origin : ∀ i j, ((net i).line j).origin ∈ Eᗮ
  axis : ∀ i j, ((net i).line j).axis ∈ Eᗮ
  strict : ∀ i s, (net i).lo (.inl s) < (net i).hi s

attribute [instance] AffineFiberNetworks.finiteV AffineFiberNetworks.finiteS AffineFiberNetworks.finiteR

namespace AffineFiberNetworks
variable {E : Submodule ℝ (Space n)} {atoms : Finset (Dir n)} (N : AffineFiberNetworks E atoms)
abbrev Ind := Σ i, N.S i ⊕ N.R i

def perp : ChartOrthogonality N.net (fun i => i.val) where
  origin i j := (Submodule.mem_orthogonal _ _).mp (N.origin i j) _ (N.inside i.val i.property)
  axis i j := (Submodule.mem_orthogonal _ _).mp (N.axis i j) _ (N.inside i.val i.property)

def directions (ξ : Area n) : Directions n N.Ind :=
  networkDirections N.net (fun i => i.val) (fun i => (ξ : Measure _).real {i.val}) N.perp N.strict

theorem positive (ξ : Area n) (q : N.Ind) : 0 ≤ (N.directions ξ).weight q :=
  mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ((N.net _).weight_pos _).le (ChartLine.width_pos _).le)

theorem coords (i : atoms) (j : N.S i ⊕ N.R i) (t : ℝ) : ((N.net i).line j).point t ∈ Eᗮ :=
  Eᗮ.add_mem (N.origin _ _) (Eᗮ.smul_mem t (N.axis _ _))

theorem owner (ξ : Area n) (q : N.Ind) (s : ℝ) (hs : s ∈ Ioo 0 ((N.directions ξ).len q)) :
    (N.directions ξ).unitArc q s ∈ sphericalFiber E q.1.val := by
  obtain ⟨x,r,_,_,hp,hq⟩ := networkDirections_interior N.net (fun i => i.val) _ N.perp N.strict q.1 q.2 hs
  exact (project_chart_ray E (N.inside _ q.1.property) hp (N.coords _ _ x) hq).1

theorem avoids (ξ : Area n) (q : N.Ind) (_ : (N.directions ξ).weight q ≠ 0) (t : ℝ)
    (ht : t ∈ Ioo 0 ((N.directions ξ).len q)) : (N.directions ξ).unitArc q t ∉ sphericalEquator E :=
  fun h => Set.disjoint_left.mp (equator_disjoint_fiber E q.1.val) h (N.owner ξ q t ht)

theorem short (ξ : Area n) (q : N.Ind) : (N.directions ξ).len q < Real.pi := (N.net _).angles_short _

theorem normalization {u v : Dir n} {x : Space n} {r : ℝ} (hv : v.val ∈ E) (hx : x ∈ Eᗮ)
    (hr : 0 < r) (coord : u.val = r • (v.val+x)) : Real.sqrt (1+‖x‖^2) • u.val = v.val+x := by
  have hn : ‖v.val+x‖^2 = 1+‖x‖^2 := by rw [norm_add_sq_real,(Submodule.mem_orthogonal _ _).mp hx _ hv];simp
  have nrm := congrArg norm coord
  simp only [norm_smul,Real.norm_of_nonneg hr.le,show ‖u.val‖ = 1 by simp] at nrm
  rw [←hn,Real.sqrt_sq (norm_nonneg _),coord,smul_smul,mul_comm,←nrm,one_smul]

theorem start_coords (ξ : Area n) (q : N.Ind) :
    let G := N.net q.1
    let x := G.pos (G.start q.2)
    x ∈ Eᗮ ∧ Real.sqrt (1+‖x‖^2) • (N.directions ξ).start q = q.1.val.val+x := by
  let G := N.net q.1
  let L := G.line q.2
  let t := G.lo q.2
  let u : Dir n := ⟨(N.directions ξ).start q,by simpa using (N.directions ξ).unitStart q⟩
  have eq : u.val = (radius L.width t)⁻¹ • (q.1.val.val+L.point t) := by
    simpa only [ChartLine.base,ChartLine.point,add_assoc] using circle_angle L.width_pos (q.1.val.val+L.origin) L.axis t
  have hr : 0 < (radius L.width t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos L.width_pos) (sq_nonneg _)))
  have hp := normalization (N.inside _ q.1.property) (N.coords _ _ t) hr eq
  dsimp only
  rw [←(N.net q.1).initial q.2]
  exact ⟨N.coords _ _ t,hp⟩

end AffineFiberNetworks

/-- All full intrinsic replacements preserving the mass have the same
positive-volume coefficient in the ambient chart-mass estimate. -/
theorem replacement_chart_ratio {C : Refs k} {a : MaxBlock C} (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    {ξ ν : Area d} (source : PartI.IsCoordinateArea C a e ξ) (A : Body d)
    (full : direction A = ⊤) (surf : IsSurfaceArea A ν) (mass : ν.mass = ξ.mass) :
    mv (intrinsicReplacement C a e A) (subspaceBall (blockSpace C a.val)) (ball _) /
      ((Gluing.ambientMeasure e ν).mass : ℝ) =
    mv C (subspaceBall (blockSpace C a.val)) (ball _) / (ξ.mass : ℝ) := by
  let T := intrinsicReplacement C a e A
  let B := subspaceBall (blockSpace C a.val)
  have he := OneBlock.repeated_area_eq e source A full surf mass
  have he' := congrArg (fun μ : Area (k+2) => (μ : Measure (Dir (k+2))).real univ) he
  change (PartI.area T B : Measure (Dir (k+2))).real univ = (PartI.area C B : Measure (Dir (k+2))).real univ at he'
  rw [area_mass (PartI.area_spec _ _),area_mass (PartI.area_spec _ _)] at he'
  have vol := mul_left_cancel₀ (by positivity : (((k+2 : ℕ) : ℝ)) ≠ 0) he'
  rw [Gluing.measure_map_mass,mass,mv_symm _ _ (ball _),mv_symm C _ (ball _)]
  rw [vol]

end AFStability.Graph
