import AFStability.GraphLabelledNetworks
import AFStability.GraphPositivePieces
import AFStability.GraphRealization

/-! The canonical network in every intrinsic fiber: all genuinely realized
one-dimensional faces, split at the closest point of whole lines, filtered
by strictly positive transverse mixed volume. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Set
open scoped Classical
variable {k m : ℕ} {C : Fin m → Body (k+2)} (P : PolytopeVertices C)

def rankOneLabels (W : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) : Finset P.FaceLabel :=
  Finset.univ.filter (P.RealizedOneFace W v)

def allOneFaces (W : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) :
    P.LabelledPieces W v (P.rankOneLabels W v) :=
  P.realizedFaces W v _ (fun _ h => (Finset.mem_filter.mp h).2)

def weightedPieces (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) :=
  positivePieces ((P.allOneFaces Eᗮ v).pieces) Eᗮ C v

theorem weighted_mem (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) (p : StraightPiece (k+2)) :
    p ∈ P.weightedPieces E v ↔ p ∈ (P.allOneFaces Eᗮ v).pieces ∧ 0 < p.actualWeight Eᗮ C v :=
  Finset.mem_filter

def chartBinomial (a : Finset (Fin k)) : ℝ := k.choose a.card
theorem chartBinomial_pos (a : Finset (Fin k)) : 0 < chartBinomial a := by
  unfold chartBinomial
  exact_mod_cast Nat.choose_pos (show a.card ≤ k by simpa using a.card_le_univ)

variable {E : Submodule ℝ (Space (k+2))} {atoms : Finset (Dir (k+2))} (inside : ∀ i ∈ atoms, i.val ∈ E)

def positiveNetworks (a : Finset (Fin k)) : AffineFiberNetworks E atoms :=
  P.labelledNetworks inside (fun i => P.allOneFaces Eᗮ i.val) (fun i => P.weightedPieces E i.val)
    (fun _ _ h => ((P.weighted_mem _ _ _).mp h).1)
    (fun i p => p.actualWeight Eᗮ C i.val / chartBinomial a)
    (fun _ _ hp => div_pos ((P.weighted_mem _ _ _).mp hp).2 (chartBinomial_pos a))

theorem positiveNetworks_piece (a : Finset (Fin k)) (i : atoms) (j : ChartNetwork.PieceIndex (P.weightedPieces E i.val)) :
    ((P.positiveNetworks inside a).net i).straight j = ChartNetwork.piece (P.weightedPieces E i.val) j :=
  P.labelledNetworks_straight inside (fun i => P.allOneFaces Eᗮ i.val) (fun i => P.weightedPieces E i.val)
    (fun _ _ h => ((P.weighted_mem _ _ _).mp h).1)
    (fun i p => p.actualWeight Eᗮ C i.val / chartBinomial a)
    (fun _ _ hp => div_pos ((P.weighted_mem _ _ _).mp hp).2 (chartBinomial_pos a)) i j

theorem positiveNetworks_weight (a : Finset (Fin k)) (i : atoms) (j : ChartNetwork.PieceIndex (P.weightedPieces E i.val)) :
    ((P.positiveNetworks inside a).net i).weight j =
      (ChartNetwork.piece (P.weightedPieces E i.val) j).actualWeight Eᗮ C i.val / chartBinomial a := rfl

/-- All three estimates are simultaneous and their constants depend only
on the outside polytopes and the block, before any intrinsic atoms have
been chosen. -/
theorem positiveNetworkBounds (E : Submodule ℝ (Space (k+2))) (a : Finset (Fin k)) :
    ∃ c : OneBlock.UniformNetworkBounds, ∀ (atoms : Finset (Dir (k+2))) (inside : ∀ i ∈ atoms, i.val ∈ E),
      let N := P.positiveNetworks inside a
      (∀ i, Fintype.card (N.V i) ≤ c.vertices) ∧ (∀ i j, ‖(N.net i).pos j‖ ≤ c.radius) ∧
        ∀ i j, c.weight ≤ (N.net i).weight j := by
  obtain ⟨M,hM,bound⟩ := P.labelled_vertex_radius Eᗮ
  obtain ⟨δ,hδ,lower⟩ := uniform_positive_piece_weight P Eᗮ
  let c : OneBlock.UniformNetworkBounds := ⟨4*Fintype.card P.FaceLabel,M,δ/chartBinomial a,hM,div_pos hδ (chartBinomial_pos a)⟩
  refine ⟨c,fun atoms inside => ?_⟩
  dsimp only
  constructor
  · intro i
    change Fintype.card (↥(ChartNetwork.endpoints (P.weightedPieces E i.val))) ≤ 4*Fintype.card P.FaceLabel
    rw [Fintype.card_coe]
    have count := (P.allOneFaces Eᗮ i.val).vertex_count
    have canon (f : Fintype P.FaceLabel) : @Fintype.card P.FaceLabel f = Nat.card P.FaceLabel :=
      (@Nat.card_eq_fintype_card P.FaceLabel f).symm
    simp only [canon] at count ⊢
    apply le_trans _ count
    apply Finset.card_le_card
    intro x hx
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p,((P.weighted_mem _ _ _).mp hp).1,hx⟩
  constructor
  · intro i j
    apply bound i.val _ (P.allOneFaces Eᗮ i.val) j.val
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp j.property
    exact Finset.mem_biUnion.mpr ⟨p,((P.weighted_mem _ _ _).mp hp).1,hx⟩
  · intro i j
    have low := lower i.val (P.allOneFaces Eᗮ i.val).pieces (fun p hp => (P.allOneFaces Eᗮ i.val).axis_mem_lineAxes hp)
      _ (ChartNetwork.piece_mem (P.weightedPieces E i.val) j)
    exact div_le_div_of_nonneg_right low (chartBinomial_pos a).le

end AFStability.Graph.PolytopeVertices
