import AFStability.GraphRayTraceMeasure
import AFStability.GraphLineTrace
import AFStability.GraphIntrinsicMonotone
import AFStability.GraphRayFaces

/-! Every positive ray of a polytopal fiber ends at a direction charged by
the trace measure of the critical block. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory Filter
open scoped NNReal
variable {k : ℕ}

theorem axis_weight_mono {n m : ℕ} (W : Submodule ℝ (Space n)) (a : Dir n)
    (rank : Module.finrank ℝ W = m+1) (axis : a.val ∈ W) (U V : Fin m → Body n)
    (incl : ∀ i, U i ≤ V i) : fiberEdgeWeight W a.val U ≤ fiberEdgeWeight W a.val V := by
  let H := W ⊓ (ℝ ∙ a.val)ᗮ
  have ha : a.val ≠ 0 := by
    intro h
    have hn : ‖a.val‖ = 1 := by simp
    rw [h,norm_zero] at hn
    exact zero_ne_one hn
  have h := Submodule.finrank_add_inf_finrank_orthogonal ((Submodule.span_singleton_le_iff_mem _ _).mpr axis)
  rw [finrank_span_singleton ha,rank,inf_comm] at h
  have hr : Module.finrank ℝ H = m := by dsimp [H]; omega
  exact mixedVolume_mono_in_plane hr (fun i => projectBody H (U i))
    (fun i => projectBody H (V i)) (fun i => Set.image_mono (incl i))

/-- The area atom conclusion requires only a comparison with the exposed
bodies at the ray endpoint. All the classes of rays satisfy this comparison. -/
theorem marked_of_face_inclusion {C : Refs k} (crit : Critical C) (b : MaxBlock C)
    (poly : ∀ i ∉ b.val, isPoly (C i)) (a u : Dir (k+2))
    (axis : a.val ∈ (blockSpace C b.val)ᗮ)
    (incl : ∀ i, exposedBody ((outerSlots C b.val).get i) u ≤ exposedBody ((outerSlots C b.val).get i) a)
    (positive : 0 < fiberEdgeWeight (blockSpace C b.val)ᗮ a.val
      (fun i => exposedBody ((outerSlots C b.val).get i) u)) :
    a ∈ supp (PartI.area C (subspaceBall (blockSpace C b.val))) := by
  classical
  let E := blockSpace C b.val
  let W := Eᗮ
  let F := (outerSlots C b.val).get
  have hr := transverse_rank b
  by_cases many : 0 < (outerSlots C b.val).length
  · obtain ⟨q,σ,hq,eq,atoms⟩ := trace_measure_projected crit b poly many
    let j := subspaceNormal W
    let z : PartI.UnitNormal W := ⟨⟨a.val,axis⟩,by
      change ‖a.val - 0‖ = 1; simp⟩
    have hz : j z = a := rfl
    have ha := positive.trans_le (axis_weight_mono W a hr axis (fun i => exposedBody (F i) u)
      (fun i => exposedBody (F i) a) incl)
    have atom : 0 < (σ : Measure (PartI.UnitNormal W)).real {z} := by
      rw [atoms]; exact ha
    have pos : 0 < (σ : Measure (PartI.UnitNormal W)) {z} :=
      (ENNReal.toReal_pos_iff.mp atom).1
    have imagePos : 0 < ((σ.map j : Area (k+2)) : Measure (Dir (k+2))) {a} := by
      rw [FiniteMeasure.toMeasure_map,Measure.map_apply j.continuous.measurable (measurableSet_singleton a)]
      exact pos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hz))
    change a ∈ (PartI.area C (subspaceBall E) : Measure (Dir (k+2))).support
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    have hb : 0 < (PartI.area C (subspaceBall E) : Measure (Dir (k+2))) {a} := by
      rw [eq,FiniteMeasure.toMeasure_smul,Measure.smul_apply]
      exact ENNReal.mul_pos (by exact_mod_cast hq.ne') imagePos.ne'
    exact hb.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  · have dim : Module.finrank ℝ W = 1 := by
      change Module.finrank ℝ W = (outerSlots C b.val).length+1 at hr
      omega
    exact line_trace_direction crit b dim a axis

theorem positive_ray_marked {C : Refs k} (crit : Critical C) (b : MaxBlock C)
    (poly : ∀ i ∉ b.val, isPoly (C i)) (P : PolytopeVertices (outerSlots C b.val).get)
    (v x : Space (k+2)) (a u : Dir (k+2)) (axis : a.val ∈ (blockSpace C b.val)ᗮ)
    (ray : ∀ t ≥ (0:ℝ), x+t•a.val ∈ P.chartFace (blockSpace C b.val)ᗮ v (P.maximumPattern u.val))
    (positive : 0 < fiberEdgeWeight (blockSpace C b.val)ᗮ a.val (fun i => exposedBody ((outerSlots C b.val).get i) u)) :
    a ∈ supp (PartI.area C (subspaceBall (blockSpace C b.val))) :=
  marked_of_face_inclusion crit b poly a u axis (P.ray_exposed_le _ v x a u ray) positive

end AFStability.Graph
