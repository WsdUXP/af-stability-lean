import AFStability.GraphLabelledPieces

/-! Build the actual transverse networks over all intrinsic atoms. The
positive selection can remove any subset of the enumerated zero-weight
faces without changing the universal vertex count or endpoint radius. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Set
open scoped Classical
variable {n : ℕ} {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)
variable {E : Submodule ℝ (Space n)} {atoms : Finset (Dir n)} (inside : ∀ i ∈ atoms, i.val ∈ E)
variable {labels : atoms → Finset P.FaceLabel}
variable (Q : ∀ i : atoms,P.LabelledPieces Eᗮ i.val (labels i))
variable (chosen : atoms → Finset (StraightPiece n)) (sub : ∀ i, chosen i ⊆ (Q i).pieces)
variable (m : atoms → StraightPiece n → ℝ) (positive : ∀ i p, p ∈ chosen i → 0 < m i p)

theorem LabelledPieces.in_subspace {W : Submodule ℝ (Space n)} {v : Dir n} {l : Finset P.FaceLabel}
    (L : P.LabelledPieces W v l) {p : StraightPiece n} (hp : p ∈ L.pieces) :
    p.start ∈ W ∧ p.axis ∈ W := by
  obtain ⟨A,hA⟩ := L.provenance hp
  have hs : p.start ∈ p.carrier := by
    rw [p.carrier_as_image]
    refine ⟨0,?_,by simp [StraightPiece.point]⟩
    cases p with
    | segment x d l hl => exact ⟨le_rfl,hl⟩
    | ray x d => exact le_refl (0:ℝ)
  have hline := L.axis_mem_lineAxes hp
  obtain ⟨_,_,hd,_⟩ := mem_iUnion.mp hline
  exact ⟨((L.cell A).subface hA hs).1,hd.1⟩

def labelledNetworks : AffineFiberNetworks E atoms where
  V i := ChartNetwork.endpoints (chosen i)
  S i := ChartNetwork.boundedPieces (chosen i)
  R i := ChartNetwork.rayPieces (chosen i)
  finiteV _ := inferInstance
  finiteS _ := inferInstance
  finiteR _ := inferInstance
  net i := ChartNetwork.fromPieces (chosen i) (fun _ hp => (Q i).unit (sub i hp)) (m i) (positive i)
  inside := inside
  origin i j := by
    have h := (Q i).in_subspace P (sub i (ChartNetwork.piece_mem _ j))
    exact Eᗮ.sub_mem h.1 (Eᗮ.smul_mem _ h.2)
  axis i j := ((Q i).in_subspace P (sub i (ChartNetwork.piece_mem _ j))).2
  strict i := ChartNetwork.fromPieces_strict _ _ _ _ (fun _ hp => (Q i).strict (sub i hp))

theorem labelledNetworks_count (i : atoms) :
    Fintype.card ((P.labelledNetworks inside Q chosen sub m positive).V i) ≤ 4 * Fintype.card P.FaceLabel := by
  change Fintype.card (↥(ChartNetwork.endpoints (chosen i))) ≤ _
  rw [Fintype.card_coe]
  apply le_trans _ (Q i).vertex_count
  apply Finset.card_le_card
  intro x hx
  obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨p,sub i hp,hx⟩

theorem labelledNetworks_radius (M : ℝ)
    (bound : ∀ (v : Dir n) (l : Finset P.FaceLabel) (L : P.LabelledPieces Eᗮ v l) (x : Space n),
      x ∈ ChartNetwork.endpoints L.pieces → ‖x‖ ≤ M) (i : atoms)
    (j : (P.labelledNetworks inside Q chosen sub m positive).V i) :
    ‖((P.labelledNetworks inside Q chosen sub m positive).net i).pos j‖ ≤ M := by
  apply bound i.val _ (Q i) j.val
  obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp j.property
  exact Finset.mem_biUnion.mpr ⟨p,sub i hp,he⟩

theorem labelledNetworks_straight (i : atoms) (j : ChartNetwork.PieceIndex (chosen i)) :
    ((P.labelledNetworks inside Q chosen sub m positive).net i).straight j = ChartNetwork.piece _ j :=
  ChartNetwork.fromPieces_straight (chosen i) (fun _ hp => (Q i).unit (sub i hp)) (m i) (positive i) j

end AFStability.Graph.PolytopeVertices
