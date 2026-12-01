import AFStability.GraphCellDirections
import AFStability.GraphLineCells

/-! Uniform finiteness of the directions and positive projected mixed-volume
weights in all polytopal fiber charts. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
open scoped Pointwise
variable {n : ℕ}

theorem finite_unit_vectors_of_line (D : Submodule ℝ (Space n)) (rank : Module.finrank ℝ D = 1) :
    {d : Space n | d ∈ D ∧ ‖d‖ = 1}.Finite := by
  classical
  by_cases hn : {d : Space n | d ∈ D ∧ ‖d‖ = 1}.Nonempty
  · obtain ⟨v,hv,hv1⟩ := hn
    apply ((finite_singleton v).insert (-v)).subset
    rintro u ⟨hu,hu1⟩
    have hne : (⟨v,hv⟩ : D) ≠ 0 := by
      intro h; have h0 := congrArg Subtype.val h; change v = 0 at h0; simp [h0] at hv1
    obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one rank hne (⟨u,hu⟩ : D)
    have he : t • v = u := congrArg Subtype.val ht
    have hvv := congrArg norm he
    rw [norm_smul,hv1,hu1,mul_one,Real.norm_eq_abs] at hvv
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h] at hvv
      simp [←he,hvv]
    · rw [abs_of_neg (lt_of_not_ge h)] at hvv
      have hm : t = -1 := by linarith
      simp [←he,hm]
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact finite_empty

namespace PolytopeVertices
variable {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)

def faceDirection (W : Submodule ℝ (Space n)) (A : ∀ j, Finset (↥(P.nodes j))) :=
  W ⊓ (Submodule.span ℝ (P.pairRows A : Set (Space n)))ᗮ

def lineAxes (W : Submodule ℝ (Space n)) : Set (Space n) :=
  ⋃ A : ∀ j, Finset (↥(P.nodes j)), {d | Module.finrank ℝ (P.faceDirection W A) = 1 ∧
    d ∈ P.faceDirection W A ∧ ‖d‖ = 1}

theorem lineAxes_finite (W : Submodule ℝ (Space n)) : (P.lineAxes W).Finite := by
  classical
  apply Set.finite_iUnion
  intro A
  by_cases h : Module.finrank ℝ (P.faceDirection W A) = 1
  · exact (finite_unit_vectors_of_line _ h).subset (fun _ hx => hx.2)
  · simp [h]

theorem axis_mem_lineAxes {W : Submodule ℝ (Space n)} {v x d : Space n} (hx : x ∈ W)
    {A : ∀ j, Finset (↥(P.nodes j))} (pattern : A = P.maximumPattern (v+x))
    (rank : Module.finrank ℝ (Submodule.span ℝ (P.chartFace W v A - P.chartFace W v A)) = 1)
    (hd : d ∈ Submodule.span ℝ (P.chartFace W v A - P.chartFace W v A)) (unit : ‖d‖ = 1) :
    d ∈ P.lineAxes W := by
  rw [P.chartFace_direction W v x hx A pattern] at rank hd
  exact mem_iUnion.mpr ⟨A,rank,hd,unit⟩
end PolytopeVertices

/-- The projected mixed volume in the hyperplane in the transverse space.
Orthogonally projecting to that plane fixes the translations of the exposed
faces before intrinsic volume is evaluated. -/
def fiberEdgeWeight {m : ℕ} (W : Submodule ℝ (Space n)) (d : Space n) (F : Fin m → Body n) : ℝ :=
  let H := W ⊓ (ℝ ∙ d)ᗮ
  polarization volume (List.ofFn (fun i => H.orthogonalProjection '' (F i).carrier))

set_option maxHeartbeats 600000 in
/-- Every mixed-volume weight of a rank-one chart cell lies in the same
finite set, independent of the chart parameter. In particular every strictly
positive weight has a common strictly positive lower bound. -/
theorem finite_fiber_weights {m : ℕ} {C : Fin m → Body n} (P : PolytopeVertices C)
    (W : Submodule ℝ (Space n)) :
    ∃ (weights : Finset ℝ) (δ : ℝ), 0 < δ ∧
      ∀ d ∈ P.lineAxes W, ∀ u : Dir n,
        fiberEdgeWeight W d (fun i => exposedBody (C i) u) ∈ weights ∧
        (0 < fiberEdgeWeight W d (fun i => exposedBody (C i) u) →
        δ ≤ fiberEdgeWeight W d (fun i => exposedBody (C i) u)) := by
  classical
  let S := (fun z : Space n × (Fin m → Body n) => fiberEdgeWeight W z.1 z.2) ''
    ((P.lineAxes W) ×ˢ (range (fun u : Dir n => fun i => exposedBody (C i) u)))
  have finite : S.Finite := ((P.lineAxes_finite W).prod P.finite_exposed_tuples).image _
  let F := finite.toFinset
  let pos := insert 1 (F.filter fun x => 0 < x)
  have hn : pos.Nonempty := Finset.insert_nonempty _ _
  have hm := Finset.min'_mem pos hn
  have hpos : 0 < pos.min' hn := by
    rcases Finset.mem_insert.mp hm with e | e
    · rw [e]; norm_num
    · exact (Finset.mem_filter.mp e).2
  refine ⟨F,pos.min' hn,hpos,?_⟩
  intro d hd u
  have hmem : fiberEdgeWeight W d (fun i => exposedBody (C i) u) ∈ F :=
    finite.mem_toFinset.mpr ⟨(d,fun i => exposedBody (C i) u),⟨hd,⟨u,rfl⟩⟩,rfl⟩
  exact ⟨hmem,fun h => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmem,h⟩))⟩
end AFStability.Graph
