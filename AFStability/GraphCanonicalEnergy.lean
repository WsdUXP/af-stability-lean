import AFStability.GraphCanonicalComparison
import AFStability.GraphDirectionNetwork

/-! The mixed-volume Dirichlet identity for the finite polytopal replacements
in Lemma 1.7. The graph in a single intrinsic direction carries the unscaled
mixed volumes of its exposed faces. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Gluing Set MeasureTheory
open scoped Classical
variable {k n d m : ℕ}

theorem integral_intrinsic_atoms {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (ν : Area d) (finite : (supp ν).Finite) (f : Dir n → ℝ) :
    (∫ w : Dir d, f (embeddedDirection e w) ∂(ν : Measure _)) =
      ∑ i : intrinsicAtoms e ν finite, (ambientMeasure e ν : Measure _).real {i.val} * f i.val := by
  let p := finite.toFinset
  let g (w : p) : intrinsicAtoms e ν finite :=
    ⟨embeddedDirection e w.val,(mem_intrinsicAtoms e finite _).mpr ⟨w.val,finite.mem_toFinset.mp w.property,rfl⟩⟩
  let equiv : p ≃ intrinsicAtoms e ν finite := Equiv.ofBijective g ⟨
    fun _ _ h => Subtype.ext (embeddedDirection_injective e (congrArg Subtype.val h)),by
      intro i
      obtain ⟨w,hw,h⟩ := (mem_intrinsicAtoms e finite i.val).mp i.property
      exact ⟨⟨w,finite.mem_toFinset.mpr hw⟩,Subtype.ext h⟩⟩
  rw [Stages.integral_finite_normals (fun w : p => w.val) Subtype.val_injective ν
    (fun w hw => ⟨⟨w,finite.mem_toFinset.mpr hw⟩,rfl⟩)]
  apply Eq.trans _ (equiv.sum_comp (fun i => (ambientMeasure e ν : Measure _).real {i.val} * f i.val))
  apply Finset.sum_congr rfl
  intro w _
  change (ν : Measure _).real {w.val} * _ = (ambientMeasure e ν : Measure _).real {embeddedDirection e w.val} * _
  rw [embedded_atom_mass]
  rfl

namespace PolytopeVertices
variable {D : Fin m → Body (k+2)} (P : PolytopeVertices D)

theorem dirichlet_normalization {E : Submodule ℝ (Space (k+2))} {atoms : Finset (Dir (k+2))}
    (inside : ∀ i∈atoms,i.val∈E) (a : Finset (Fin k)) (i : atoms) (z : Virtual (k+2)) :
    ((P.positiveNetworks inside a).net i).dirichlet i.val.val z =
      (P.directionGraph E i.val).dirichlet i.val.val z / (k.choose a.card : ℝ) := by
  let G := (P.positiveNetworks inside a).net i
  let F := P.directionGraph E i.val
  change (∑ j, G.weight j * G.edgeEnergy i.val.val z j) = (∑ j, F.weight j * F.edgeEnergy i.val.val z j)/_
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have weight : G.weight j = F.weight j / (k.choose a.card : ℝ) := rfl
  have same : G.edgeEnergy i.val.val z j = F.edgeEnergy i.val.val z j := by cases j <;> rfl
  rw [weight,same];ring
end PolytopeVertices
end AFStability.Graph

namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Gluing Graph Set MeasureTheory
open scoped Classical
variable {k d : ℕ}

/-- Equation (graph-energy). The transverse integral is taken against the
intrinsic surface area measure in dimension d. Its integrand is the sum
of the squared derivatives of x ↦ z(v + x) along the positive pieces,
weighted by their actual mixed volumes. -/
theorem canonical_graph_energy {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i∉a.val,isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (P : PolytopeVertices (outerSlots C a.val).get)
    (A : Body d) (ν : Area d) (full : direction A = ⊤) (surf : IsSurfaceArea A ν)
    (hA : isPoly A) (ctr : (0 : Space d) ∈ A.carrier) (finite : (supp ν).Finite)
    (z : Virtual (k+2)) (zero : ∀ u ∈ supp (PartI.area C (subspaceBall (blockSpace C a.val))), eval z u=0) :
    let E := blockSpace C a.val
    let H := equatorialSubdivision a e poly (finite_transverse_support hc a poly).toFinset;
    -(k+2:ℝ) * form (intrinsicReplacement C a e A) z z = H.angularEnergy A z +
      (∫ w : Dir d, (P.directionGraph E (embeddedDirection e w)).dirichlet (embeddedDirection e w).val z
        ∂(ν : Measure _)) / ((k+1:ℝ) * (k.choose a.val.card : ℝ)) := by
  intro E H
  let U := (finite_transverse_support hc a poly).toFinset
  let T := intrinsicReplacement C a e A
  let N := canonicalNetworks a P e ν finite
  let η := ambientMeasure e ν
  let B := N.directions η
  let q (u : Dir (k+2)) := (P.directionGraph E u).dirichlet u.val z
  let m (i : intrinsicAtoms e ν finite) := (η : Measure _).real {i.val}
  obtain ⟨fan,balanced⟩ := canonicalFanComparison hc a poly e ν P A ν full surf hA ctr ⟨finite,rfl,rfl⟩
  have ray (i) (r : N.R i) : homogeneousEval z ((N.net i).line (.inr r)).axis = 0 := by
    obtain ⟨u,hu,eq⟩ := P.positiveNetworks_marked hc a poly (intrinsicAtoms_inside e finite) i r
    change u.val = ((N.net i).line (.inr r)).axis at eq
    rw [←eq,homogeneousEval_dir,zero u ((finite_transverse_support hc a poly).mem_toFinset.mp hu)]
  have en := H.energy_of_refinements A T B fan z
  have angular := network_angular_sum N.net (fun i => i.val) m N.perp N.strict balanced z ray
  rw [show (∑ j, B.weight j * (let f := fun t => homogeneousEval z (B.arc j t)
      ∫ t in (0:ℝ)..B.len j, deriv f t^2-f t^2)) = ∑ i, m i * (N.net i).dirichlet i.val.val z from angular] at en
  have raw (i : intrinsicAtoms e ν finite) : (N.net i).dirichlet i.val.val z = q i.val / (k.choose a.val.card : ℝ) :=
    P.dirichlet_normalization (intrinsicAtoms_inside e finite) a.val i z
  have quad := integral_intrinsic_atoms e ν finite q
  change (∫ w : Dir d, q (embeddedDirection e w) ∂(ν : Measure _)) = ∑ i, m i * q i.val at quad
  change -(k+2:ℝ) * form T z z = H.angularEnergy A z + (∫ w : Dir d, q (embeddedDirection e w) ∂(ν : Measure _)) / _
  have scaled (i : intrinsicAtoms e ν finite) : m i * (N.net i).dirichlet i.val.val z =
      (m i * q i.val) / (k.choose a.val.card : ℝ) := by rw [raw,mul_div_assoc]
  rw [en,quad]
  simp only [scaled]
  rw [←Finset.sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The companion equatorial bound in Lemma 1.7. Its constant is chosen
at the fixed reference and works for every finite polytopal replacement
with the same equatorial coefficients. In particular its equatorial
quadratic form is nonnegative on all zero traces. -/
theorem canonical_equatorial_bound_of_weights {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i∉a.val,isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (P : PolytopeVertices (outerSlots C a.val).get)
    (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ) (A₁ : Body d) (ν₁ : Area d)
    (full₁ : direction A₁ = ⊤) (surf₁ : IsSurfaceArea A₁ ν₁) (poly₁ : isPoly A₁)
    (ctr₁ : (0 : Space d) ∈ A₁.carrier) (data₁ : SampleData ξ ν₁) :
    let E := blockSpace C a.val
    let U := (finite_transverse_support hc a poly).toFinset
    let H := equatorialSubdivision a e poly U
    ∃ K ≥ (0:ℝ), ∀ (A : Body d) (ν : Area d), direction A = ⊤ → IsSurfaceArea A ν →
      isPoly A → (0 : Space d) ∈ A.carrier → (supp ν).Finite → H.coefficient A = H.coefficient A₁ →
      ∀ z : Virtual (k+2), (∀ u∈U,eval z u = 0) →
      0 ≤ H.angularEnergy A z ∧
        absIntegral ((PartI.area (intrinsicReplacement C a e A) (ball _)).restrict (sphericalEquator E))
          (virtualTrace _ z) ≤ K * Real.sqrt (H.angularEnergy A z) := by
  intro E U H
  let N := canonicalNetworks a P e ν₁ data₁.1
  let η := ambientMeasure e ν₁
  obtain ⟨fan,_⟩ := canonicalFanComparison hc a poly e ξ P A₁ ν₁ full₁ surf₁ poly₁ ctr₁ data₁
  obtain ⟨c,bounded⟩ := P.positiveNetworkBounds E a.val
  have rad : ∀ i j, ‖(N.net i).pos j‖ ≤ c.radius :=
    (bounded _ (intrinsicAtoms_inside e data₁.1)).2.1
  have marks (i) (r : N.R i) : ∃ u∈(U : Set (Dir (k+2))),u.val = ((N.net i).line (.inr r)).axis :=
    P.positiveNetworks_marked hc a poly (intrinsicAtoms_inside e data₁.1) i r
  have foot := networkDirections_footprints N.net (fun i => i.val) (fun i => (η : Measure _).real {i.val})
    N.perp N.strict E (fun i => N.inside _ i.property) (U : Set _) c.radius N.origin N.axis rad marks
  have base : supp (PartI.area C (subspaceBall E)) ⊆ (U : Set _) :=
    fun u hu => (finite_transverse_support hc a poly).mem_toFinset.mpr hu
  obtain ⟨K,hK,ref⟩ := H.reference_control_for_sample hc poly ξ source A₁ ν₁ full₁ surf₁ poly₁ data₁
    (N.directions η) fan (N.positive _) U base c.radius foot
  refine ⟨K,hK,fun A ν full surf hA ctr finite same z zero => ?_⟩
  let F := canonicalNetworks a P e ν finite
  let μ := ambientMeasure e ν
  obtain ⟨actual,_⟩ := canonicalFanComparison hc a poly e ν P A ν full surf hA ctr ⟨finite,rfl,rfl⟩
  have enc : H.angularEnergy A z = H.angularEnergy A₁ z := by
    unfold EquatorialSubdivision.angularEnergy;rw [same]
  have areaEq : H.area A = H.area A₁ := by
    apply FiniteMeasure.toMeasure_injective
    change H.arclength A = H.arclength A₁
    unfold EquatorialSubdivision.arclength;rw [same]
  rw [H.restrict_area_of_refinements A _ (F.directions μ) actual (F.positive μ) (F.avoids μ),areaEq,enc]
  exact ref z zero

end AFStability.OneBlock
