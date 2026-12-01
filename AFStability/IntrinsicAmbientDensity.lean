import AFStability.IntrinsicPartI
import AFStability.Normalization

/-! Transport of the single Part I intrinsic density to the ambient sphere. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFStability
open AFPart2 AFPart2.Geometry
variable {k n d : ℕ}

theorem lift_intrinsic_virtual {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (r : Virtual d) : ∃ v ∈ blockVirtual E, restrictedTrace e v = virtualTrace d r := by
  obtain ⟨K,L,he⟩ := eval_is_difference r
  let v := atom (embeddedBody e K) - atom (embeddedBody e L)
  refine ⟨v,Submodule.sub_mem _ (atom_mem_blockVirtual (embeddedBody_inside e K))
    (atom_mem_blockVirtual (embeddedBody_inside e L)),?_⟩
  ext u
  change eval v (embeddedDirection e u) = eval r u
  simp [v,he,supportFn_embeddedBody]

theorem full_of_embedded_full {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (A : Body d) (h : direction (embeddedBody e A) = E) : direction A = ⊤ := by
  let j := E.subtype.comp e.toLinearEquiv.toLinearMap
  have inj : Function.Injective j := Subtype.val_injective.comp e.injective
  apply Submodule.map_injective_of_injective inj
  have he : Submodule.map j (direction A) = direction (embeddedBody e A) := by
    change Submodule.map j (Submodule.span ℝ (A.carrier-A.carrier)) = Submodule.span ℝ (j '' A.carrier - j '' A.carrier)
    rw [Submodule.map_span,Set.image_sub]
  rw [he,h]
  ext x
  constructor
  · intro hx
    refine ⟨e.symm ⟨x,hx⟩,Submodule.mem_top,?_⟩
    simp [j]
  · rintro ⟨y,_,rfl⟩
    exact (e y).property

private theorem inv_chart_measure {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (μ : Area n) (inside : ∀ u ∈ supp μ, (u : Space n) ∈ E) :
    ∃ ξ : Area d, ∀ v : Virtual n, moment ξ (restrictedTrace e v) = moment μ (virtualTrace n v) := by
  let j := embeddedDirection e
  have inj : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun u : Dir n => (u : Space n)) he
  have hj := (j.continuous.isClosedEmbedding inj).measurableEmbedding
  have hin : ∀ᵐ u ∂(μ : Measure (Dir n)), u ∈ range j := by
    filter_upwards [ae_mem_supp μ] with x hx
    let y : E := ⟨(x : Space n),inside x hx⟩
    have hy : ‖y‖ = 1 := by simpa [y,Metric.mem_sphere,dist_zero_right] using x.property
    have hu : e.symm y ∈ Metric.sphere (0 : Space d) 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right,e.symm.norm_map] using hy
    refine ⟨⟨e.symm y,hu⟩,?_⟩
    apply Subtype.ext
    change (e (e.symm y) : Space n) = _
    rw [e.apply_symm_apply]
  let ξ := FiniteMeasure.comap j μ
  have he : Measure.map j (ξ : Measure (Dir d)) = (μ : Measure (Dir n)) := by
    rw [show (ξ : Measure (Dir d)) = Measure.comap j (μ : Measure _) from FiniteMeasure.toMeasure_comap j μ,
      hj.map_comap,Measure.restrict_eq_self_of_ae_mem hin]
  refine ⟨ξ,fun v => ?_⟩
  change _ = ∫ u, eval v u ∂(μ : Measure (Dir n))
  rw [←he, integral_map j.continuous.aemeasurable (continuous_eval v).aestronglyMeasurable]
  rfl

namespace PartI
/-- Lemma 4.1 on an ambient sphere follows from its intrinsic-coordinate
form. The density is lifted once, before the collection and measure vary. -/
theorem block_density_ambient_of_coordinates (C : Refs k) (hc : Critical C) (a : MaxBlock C)
    (K X : Body (k+2)) :
    ∃ r ∈ blockVirtual (blockSpace C a.val), ∀ D : Refs k,
      (∀ i ∉ a.val, D i = C i) →
      (D = C ∨ ∃ A : Body (k+2), A.carrier ⊆ (blockSpace C a.val : Set _) ∧
        direction A = blockSpace C a.val ∧ ∀ i ∈ a.val, D i = A) →
      ∀ μ, IsIntrinsicArea D a.val (blockSpace C a.val) μ →
      mv D K X = blockIntegral μ r := by
  let E := blockSpace C a.val
  let e := intrinsicCoordinates C a
  obtain ⟨v,hv⟩ := critical_volume_density_4_1 hc a e K X
  obtain ⟨r,hr,htrace⟩ := lift_intrinsic_virtual e v
  refine ⟨r,hr,?_⟩
  intro D hD hchange μ hμ
  obtain ⟨ξ,hξ⟩ := inv_chart_measure e μ hμ.1
  have harea : HasBlockMeasure C a e D ξ := by
    rcases hchange with rfl | ⟨A,hA,hdir,hs⟩
    · refine .unchanged (fun _ _ => rfl) (fun J hj => ?_)
      exact (hξ (atom J)).trans (by simpa [moment,virtualTrace] using hμ.2 J hj)
    · obtain ⟨J,rfl⟩ := preimage_local_body e A hA
      refine .repeated J (full_of_embedded_full e J hdir) hs ?_
      intro Y
      have h := (hξ (atom (embeddedBody e Y))).trans
        (by simpa [moment,virtualTrace] using hμ.2 (embeddedBody e Y) (embeddedBody_inside e Y))
      have hlen : blockDim C a - 1 = a.val.card := by
        change Module.finrank ℝ E - 1 = a.val.card
        rw [show Module.finrank ℝ E = a.val.card + 1 from a.property.1.2]
        omega
      rw [repeated_intrinsic_volume a e J Y hs] at h
      simpa [moment,restrictedTrace,virtualTrace,supportFn_embeddedBody,hlen] using h
  calc
    mv D K X = moment ξ (virtualTrace _ v) := hv D hD ξ harea
    _ = moment ξ (restrictedTrace e r) := congrArg (moment ξ) htrace.symm
    _ = blockIntegral μ r := hξ r

end PartI
end AFStability
