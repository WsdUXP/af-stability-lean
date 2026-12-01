import AFStability.GluingGeometry
import AFPart2.FacetVariation

/-! Block projection in Lemma 2.2, evaluated also on the virtual
representative of the absolute value of a block support function. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace AFStability.Gluing
variable {k : ℕ}

theorem component_linear {C : Refs k} {a : MaxBlock C} {ξ : Area (k+2)} {v : Space (k+2)}
    (hv : v ∈ blockSpace C a.val) (hz : (∫ x, linearFn v x ∂(ξ : Measure (Dir (k+2)))) = 0) :
    lin _ v ∈ component C a ξ := by
  refine ⟨atom (pointBody v),⟨atom_mem_blockVirtual ?_,?_⟩,?_⟩
  · intro x hx
    change x ∈ ({v} : Set _) at hx
    exact (Set.mem_singleton_iff.mp hx) ▸ hv
  · change blockIntegral ξ (atom (pointBody v)) = 0
    simpa [blockIntegral] using hz
  · ext x
    change eval (atom (pointBody v)) x = linearFn v x
    simp

theorem projected_component {C : Refs k} {a : MaxBlock C} {ξ : Area (k+2)}
    (D D' : Refs k) (X Y : Body (k+2)) {t : ℝ}
    (ratio : ∀ z ∈ blockVirtual (blockSpace C a.val), form D z (atom X) = t * form D' z (atom Y))
    {f : Fn (k+2)} (hf : f ∈ component C a ξ) :
    absIntegral (PartI.area D X) f = t * absIntegral (PartI.area D' Y) f := by
  obtain ⟨z,⟨hz,_⟩,rfl⟩ := hf
  obtain ⟨b,hb,habs⟩ := blockVirtual_abs _ hz
  change (∫ u, |eval z u| ∂(PartI.area D X : Measure _)) =
    t * ∫ u, |eval z u| ∂(PartI.area D' Y : Measure _)
  simp_rw [← habs]
  rw [virtual_area_representation D X _ (PartI.area_spec D X),
    virtual_area_representation D' Y _ (PartI.area_spec D' Y),ratio b hb]
  ring

/-- Only geometric data for the comparison of the two actual area measures:
the source spans the orthogonal sphere, block projection relates their
signed mixed volumes, and §1 intrinsic duality applies to each component. -/
structure ComparisonGeometry (C : Refs k) (a b : MaxBlock C)
    (ξ : Unchanged a b → Area (k+2)) (E : Submodule ℝ (Space (k+2)))
    (D D' : Refs k) (X Y : Body (k+2)) : Prop where
  span : Submodule.span ℝ (Subtype.val '' supp (PartI.area D' Y)) = Eᗮ
  centered : ∀ i (v : Space (k+2)), (∫ x, linearFn v x ∂(ξ i : Measure (Dir (k+2)))) = 0
  factors : ∀ i : Unchanged a b, ∃ t ≥ (0 : ℝ), ∀ z ∈ blockVirtual (blockSpace C i.val.val),
    form D z (atom X) = t * form D' z (atom Y)
  dual : ∀ w ∈ unchangedSpace C a b ξ, ∀ (s : Space (k+2)) (χ : Unchanged a b → Fn (k+2)),
    w = lin _ s + ∑ i, χ i → (∀ i, χ i ∈ component C i.val (ξ i)) →
    ∀ i, ∃ v ∈ blockSpace C i.val.val,
      absIntegral (PartI.area D' Y) (χ i - lin _ v) ≤ absIntegral (PartI.area D' Y) w

theorem ComparisonGeometry.compare {C : Refs k} {a b : MaxBlock C}
    {ξ : Unchanged a b → Area (k+2)} {E : Submodule ℝ (Space (k+2))}
    {D D' : Refs k} {X Y : Body (k+2)} (G : ComparisonGeometry C a b ξ E D D' X Y) :
    ∃ K : ℝ, 0 ≤ K ∧ TraceComparison E (PartI.area D X) (PartI.area D' Y) (unchangedSpace C a b ξ) K := by
  classical
  choose t ht he using G.factors
  let p := ∑ i, t i
  have hp : 0 ≤ p := Finset.sum_nonneg fun i _ => ht i
  obtain ⟨q,hq,hlin⟩ := linearControl E (PartI.area D X) (PartI.area D' Y) G.span
  have hs : orthogonalSupport E (PartI.area D' Y) := by
    intro x hx
    rw [← G.span]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  refine ⟨p * Fintype.card (Unchanged a b) + q * (1 + Fintype.card (Unchanged a b)),by positivity,?_⟩
  apply traceCompare E _ _ (unchangedSpace C a b ξ) (fun i : Unchanged a b => component C i.val (ξ i)) hp hq
    (fun _ hw => hw) _ _ (hlin.self_of_nhds hs)
  · intro w hw s χ hh hz i
    obtain ⟨v,hv,h⟩ := G.dual w hw s χ hh hz i
    exact ⟨v,component_linear hv (G.centered i v),h⟩
  · intro i z hz
    rw [projected_component D D' X Y (he i) hz]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i))
      (absIntegral_nonneg _ _)

end AFStability.Gluing
