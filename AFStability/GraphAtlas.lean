import AFStability.GraphRealization
import AFStability.GraphNetworkFibers
import AFStability.GraphSelectedReference
import AFStability.TheoremOneFromCharts

/-! Reduction of the measured atlas, and hence Theorem 1, to the actual
positive-face networks and their common polytopal normal-fan refinements. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Gluing Graph Set MeasureTheory
variable {k d : ℕ}

private def constants (c : UniformNetworkBounds) (k : ℕ) {mass volume K : ℝ} (hm : 0 ≤ mass)
    (hv : 0 ≤ volume) (hK : 0 ≤ K) : ChartConstants where
  vertices := c.vertices
  radius := c.radius
  weight := c.weight
  mass := (2*Real.sqrt (1+c.radius^2)*((k+2:ℕ):ℝ))*(volume/mass)
  total := mass
  energy := (k+1:ℝ)*(k+2:ℝ)
  equator := K*Real.sqrt (k+2:ℝ)
  radius_nonneg := c.radius_nonneg
  weight_pos := c.weight_pos
  mass_nonneg := mul_nonneg (by positivity) (div_nonneg hv hm)
  total_nonneg := hm
  energy_nonneg := by positivity
  equator_nonneg := mul_nonneg hK (Real.sqrt_nonneg _)

theorem atlas_of_realized_networks {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i ∉ a.val, isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d)
    (source : PartI.IsCoordinateArea C a e ξ) (geom : PolytopalNetworkRealization hc a poly e ξ) :
    Nonempty (AtlasFamily C a e ξ) := by
  classical
  let U := (finite_transverse_support hc a poly).toFinset
  let H := equatorialSubdivision a e poly U
  let E := blockSpace C a.val
  let unit := ball (k+2)
  have base : supp (PartI.area C (subspaceBall E)) = (U : Set _) :=
    (Set.Finite.coe_toFinset (finite_transverse_support hc a poly)).symm
  obtain ⟨c,realize⟩ := geom
  obtain ⟨m,g,A₁,ν₁,full₁,surf₁,poly₁,ctr₁,data₁,_,agreement⟩ := H.select_reference hc ξ source
  obtain ⟨S₁⟩ := realize A₁ ν₁ full₁ surf₁ poly₁ ctr₁ data₁
  let F₁ := S₁.network
  have footprint := networkDirections_footprints F₁.net (fun i => i.val)
    (fun i => (ambientMeasure e ν₁ : Measure _).real {i.val}) F₁.perp F₁.strict E
    (fun i => F₁.inside _ i.property) (U : Set _) c.radius F₁.origin F₁.axis S₁.radius S₁.marked
  obtain ⟨K,hK,reference⟩ := H.reference_control_for_sample hc poly ξ source A₁ ν₁ full₁ surf₁ poly₁ data₁
    (F₁.directions (ambientMeasure e ν₁)) S₁.fan (F₁.positive _) U base.le c.radius footprint
  have massPos := intrinsic_mass_positive hc a e ξ source
  let c' := constants c k massPos.le (PartI.nonnegative C (subspaceBall E) unit) hK
  refine ⟨⟨U,base,m,g,c',?_⟩⟩
  intro A ν full surf hpoly hzero data hmatch z _ vanishes
  obtain ⟨S⟩ := realize A ν full surf hpoly hzero data
  let F := S.network
  let T := intrinsicReplacement C a e A
  let μ := PartI.area T unit
  let η := ambientMeasure e ν
  let B := F.directions η
  let Q := H.directions A
  let X : LocalBody C a := ⟨embeddedBody e A,embeddedBody_inside e _,embeddedBody_full e A full⟩
  let b := replaceLabel hc a X a
  have spaces : blockSpace T b.val = E := label_space hc a X a
  have intrinsic : IsIntrinsicArea T b.val E η := by
    rw [show b.val = a.val from label_val _ _ _ _]
    exact ambient_repeated a A surf (fun i hi => by simp [T,intrinsicReplacement,hi])
  have ηmass : η.mass = ξ.mass := (measure_map_mass _ e ν).trans data.2.1
  have ηpos : 0 < (η.mass:ℝ) := ηmass.symm ▸ massPos
  have ray (i) (r : F.R i) : homogeneousEval z ((F.net i).line (.inr r)).axis = 0 := by
    obtain ⟨u,hu,eq⟩ := S.marked i r
    rw [←eq,homogeneousEval_dir,vanishes u hu]
  let D := ∑ i : S.atoms, (η : Measure _).real {i.val} * (F.net i).dirichlet i.val.val z
  have iden : B.transverseEnergy z = D / (k+1:ℝ) := by
    apply congrArg (fun t : ℝ => t/(k+1:ℝ))
    exact network_angular_sum F.net (fun i => i.val) _ F.perp F.strict S.balanced z ray
  have dpos : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg ((F.net i).dirichlet_nonneg _ _)
  have match' := agreement A ν full surf hmatch
  have ⟨eqBound,enBound⟩ := H.controlled_split_of_matching A A₁ T B S.fan (F.positive η)
    (F.avoids η) z (iden ▸ div_nonneg dpos (by positivity)) match'.1 (match'.2 z) hK (reference z vanishes)
  have de : D ≤ c'.energy * (-form T z z) := by
    rw [iden] at enBound
    have hh := (div_le_iff₀ (by positivity : 0 < (k+1:ℝ))).mp enBound
    exact hh.trans_eq (by dsimp only [c',constants];ring)
  have Qpos (j) : 0 ≤ Q.weight j := mul_nonneg (by positivity) (H.coefficient_nonneg A j)
  have Qeq (j t) : (Q.unitArc j t).val ∈ Eᗮ := by
    rw [show Q.unitArc j t = _ from H.directions_arc A j t];exact H.arc_mem_equator _ _
  have actual := (Q.append B).ball_area_eq T S.fan (PartI.exists_area T) (F.whole_nonneg Q Qpos η) μ (PartI.area_spec _ _)
  have fiber (i : S.atoms) := F.density Q Qpos Qeq η μ actual i
  have ratio := replacement_chart_ratio e source A full surf data.2.1
  have mBound (i : S.atoms) : ((μ.restrict (sphericalFiber E i.val)) : Measure (Dir (k+2))).real univ ≤
      c'.mass*(η : Measure _).real {i.val} := by
    apply (F.bounded_mass b spaces Q Qpos η intrinsic ηpos S.covers unit i (fiber i) c.radius (S.radius i)).trans_eq
    change (_ * mv T (subspaceBall E) unit / (η.mass:ℝ))*_ = (_*(_/(ξ.mass:ℝ)))*_
    rw [mul_div_assoc,ratio]
  have chart := MeasuredCharts.ofNetworks (T:=T) (ξ:=η) b (spaces.symm ▸ intrinsic) unit S.atoms
    (by simpa only [spaces] using F.inside) S.covers c' z (-form T z z) F.net S.count S.connected S.radius S.lower
    ray (ηmass ▸ le_refl _) (by simpa only [spaces] using mBound)
    (by simpa only [spaces] using eqBound) de
    (by simpa only [spaces] using fun i => F.partial_coordinates Q Qpos η μ i (fiber i))
  exact ⟨cast (congrArg (fun E' => MeasuredCharts c' E' μ z (-form T z z)) spaces) chart⟩

end AFStability.OneBlock

namespace AFStability
open AFPart2.Geometry OneBlock

def OneBlockNetworkExistence : Prop := ∀ (k d : ℕ) (C : Refs k) (a : MaxBlock C)
  (hc : Critical C) (_ : centeredRefs C) (poly : ∀ i ∉ a.val, isPoly (C i))
  (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d),
  PartI.IsCoordinateArea C a e ξ → PolytopalNetworkRealization hc a poly e ξ

theorem theoremOne_of_networks (geometry : OneBlockNetworkExistence) : TheoremOne := by
  apply theoremOne_of_charts
  intro k d C a e ξ hc center hp src
  exact OneBlock.atlas_of_realized_networks hc a hp e ξ src (geometry k d C a hc center hp e ξ src)

end AFStability
