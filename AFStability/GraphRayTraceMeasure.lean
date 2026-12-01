import AFStability.GraphProjectedFaceAxis
import AFStability.GluingProjections
import AFPart2.BlockPositivity

/-! The area measure tested by the ball of a critical subspace is the
positive scalar image of the mixed area measure of the projected outside
bodies in the orthogonal complement. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry MeasureTheory Set
open scoped NNReal
variable {k : ℕ}

def outerSlots (C : Refs k) (s : Finset (Fin k)) : List (Body (k+2)) :=
  ((Finset.univ \ s).sort (· ≤ ·)).map C

theorem outerSlots_length (C : Refs k) (s : Finset (Fin k)) :
    (outerSlots C s).length = k-s.card := by simp [outerSlots,Finset.card_sdiff_of_subset]

theorem projected_outer_poly {C : Refs k} (s : Finset (Fin k)) (W : Submodule ℝ (Space (k+2)))
    (poly : ∀ i ∉ s, isPoly (C i)) (j : Fin (outerSlots C s).length) :
    ∃ T : Finset W, (projectBody W ((outerSlots C s).get j)).carrier = convexHull ℝ (T : Set W) := by
  classical
  have h := List.get_mem (outerSlots C s) j
  simp only [outerSlots,List.mem_map] at h
  obtain ⟨i,hi,he⟩ := h
  change C i = (outerSlots C s).get j at he
  rw [←he]
  obtain ⟨T,hT⟩ := poly i (by simpa using hi)
  let f := W.orthogonalProjection.toLinearMap
  refine ⟨T.image f,?_⟩
  change f '' (C i).carrier = _
  rw [hT,Finset.coe_image,LinearMap.image_convexHull]

theorem transverse_rank {C : Refs k} (b : MaxBlock C) :
    Module.finrank ℝ (blockSpace C b.val)ᗮ = (outerSlots C b.val).length+1 := by
  have h := (blockSpace C b.val).finrank_add_finrank_orthogonal
  rw [b.property.1.2,finrank_euclideanSpace_fin] at h
  rw [outerSlots_length]
  have hc := b.val.card_le_univ
  simp only [Fintype.card_fin] at hc
  omega

theorem trace_measure_projected {C : Refs k} (crit : Critical C) (b : MaxBlock C)
    (poly : ∀ i ∉ b.val, isPoly (C i)) (many : 0 < (outerSlots C b.val).length) :
    let E := blockSpace C b.val
    let W := Eᗮ
    let F := (outerSlots C b.val).get
    ∃ (q : ℝ≥0) (σ : FiniteMeasure (PartI.UnitNormal W)), 0 < q ∧
      PartI.area C (subspaceBall E) = q • σ.map (subspaceNormal W) ∧
      (∀ a, (σ : Measure (PartI.UnitNormal W)).real {a} =
        fiberEdgeWeight W a.val.val (fun i => exposedBody (F i) (subspaceNormal W a))) := by
  classical
  intro E W F
  let L := outerSlots C b.val
  let r := L.length
  let B := subspaceBall E
  let μ := PartI.area C B
  obtain ⟨σ,rep,_,atoms⟩ := PartI.polyhedral_area (V := W) (r := r) many (transverse_rank b)
    (fun i => projectBody W (F i)) (projected_outer_poly b.val W poly)
  let τ : Area (k+2) := σ.map (subspaceNormal W)
  let q := ((k+2:ℕ):ℝ) * intrinsicFor C b.val E B / ((Nat.choose (k+2) (b.val.card+1) : ℝ) * (r+1 : ℝ))
  have sub : ∀ i ∈ b.val, direction (C i) ≤ E := fun i hi => le_iSup₂_of_le i hi le_rfl
  have hB : B.carrier ⊆ E := fun _ h => h.2
  have push (K : Body (k+2)) :
      ∫ u, supportFn K u ∂(τ : Measure (Dir (k+2))) =
        (r+1:ℝ) * complementVolume C b.val E K := by
    have rr := rep (projectBody W K)
    change (∫ u, supportFn K u ∂((σ.map (subspaceNormal W)) : Measure (Dir (k+2)))) = _
    rw [FiniteMeasure.toMeasure_map,integral_map (subspaceNormal W).continuous.aemeasurable (continuous_supportFn K).aestronglyMeasurable]
    simp_rw [normalSupport_project] at rr
    refine rr.trans ?_
    congr 2
    have eq : List.ofFn (fun i : Fin r => (projectBody W (F i)).carrier) =
        ((Finset.univ \ b.val).sort (· ≤ ·)).map (fun i => W.orthogonalProjection '' (C i).carrier) := by
      change List.ofFn ((fun K : Body (k+2) => W.orthogonalProjection '' K.carrier) ∘ L.get) = _
      rw [← List.map_ofFn,List.ofFn_get]
      simp [L,outerSlots,List.map_map,Function.comp_def]
    rw [eq]
    rfl
  have prop (K : Body (k+2)) :
      ∫ u, supportFn K u ∂(μ : Measure (Dir (k+2))) =
        q * ∫ u, supportFn K u ∂(τ : Measure (Dir (k+2))) := by
    change (∫ u, supportFn K u ∂(PartI.area C B : Measure (Dir (k+2)))) = _
    rw [PartI.area_spec,mv_symm C K B,PartI.saturated_projection C b.val E b.property.1.2 sub B K hB,push]
    dsimp [q]; push_cast
    field_simp
  have pos : 0 < form C (atom B) (atom (ball _)) :=
    (blockBall_tests_of_spaces (T:=C) crit (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)).2.2 b
  have hp : 0 < ∫ u, supportFn (ball _) u ∂(μ : Measure (Dir (k+2))) := by
    rw [show μ = PartI.area C B from rfl,PartI.area_spec,mv_symm C _ B]
    rw [form_atom] at pos
    positivity
  have hτ : 0 ≤ ∫ u, supportFn (ball _) u ∂(τ : Measure (Dir (k+2))) := by simp
  rw [prop] at hp
  have qp := pos_of_mul_pos_left hp hτ
  let q' : ℝ≥0 := ⟨q,qp.le⟩
  refine ⟨q',σ,qp,?_,fun a => (atoms a).trans (axis_face_polarization W F a)⟩
  apply eq_of_supportFn_integrals
  intro K
  rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
  exact prop K

end AFStability.Graph
