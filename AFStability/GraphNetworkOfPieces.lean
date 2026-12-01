import AFStability.GraphActualNetworks
import AFStability.GraphPieceEnumeration

/-! The canonical affine network whose vertices are the distinct endpoints
of a finite set of true segments and rays. The origin of each edge's line
is its perpendicular foot from the chart origin. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
open scoped Classical
variable {n : ℕ}

namespace StraightPiece

def bounded : StraightPiece n → Bool
  | .segment .. => true
  | .ray .. => false

def length : StraightPiece n → ℝ
  | .segment _ _ l _ => l
  | .ray .. => 0

def offset (p : StraightPiece n) : ℝ := inner ℝ p.start p.axis
def foot (p : StraightPiece n) : Space n := p.start - p.offset • p.axis

def line (p : StraightPiece n) (unit : ‖p.axis‖ = 1) : ChartLine n where
  origin := p.foot
  axis := p.axis
  unit := unit
  perpendicular := by simp [foot,offset,inner_sub_left,real_inner_smul_left,unit]

theorem line_point (p : StraightPiece n) (unit : ‖p.axis‖ = 1) (t : ℝ) :
    (p.line unit).point (p.offset+t) = p.point t := by
  simp only [ChartLine.point,line,foot,add_smul,point]
  abel

theorem mem_end_start (p : StraightPiece n) : p.start ∈ p.endSet := by cases p <;> simp [start,endSet]
theorem mem_end_stop (p : StraightPiece n) : p.point p.length ∈ p.endSet := by cases p <;> simp [point,length,start,axis,endSet]

end StraightPiece

namespace ChartNetwork
variable (P : Finset (StraightPiece n))

def endpoints : Finset (Space n) := P.biUnion StraightPiece.endSet
def boundedPieces : Finset (StraightPiece n) := P.filter (fun p => p.bounded = true)
def rayPieces : Finset (StraightPiece n) := P.filter (fun p => p.bounded = false)

abbrev PieceIndex := ↥(boundedPieces P) ⊕ ↥(rayPieces P)
def piece : PieceIndex P → StraightPiece n := Sum.elim Subtype.val Subtype.val

theorem piece_mem (j : PieceIndex P) : piece P j ∈ P := by
  cases j with
  | inl s => exact (Finset.mem_filter.mp s.property).1
  | inr r => exact (Finset.mem_filter.mp r.property).1

theorem piece_surjective (p : StraightPiece n) (hp : p ∈ P) : ∃ j, piece P j = p := by
  cases h : p.bounded with
  | true => exact ⟨.inl ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩,rfl⟩
  | false => exact ⟨.inr ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩,rfl⟩

theorem endpoints_card : (endpoints P).card ≤ 2*P.card := calc
  _ ≤ ∑ p ∈ P,p.endSet.card := Finset.card_biUnion_le
  _ ≤ ∑ _ ∈ P,2 := Finset.sum_le_sum (fun p _ => p.endSet_card)
  _ = _ := by simp [mul_comm]

def fromPieces (unit : ∀ p ∈ P, ‖p.axis‖ = 1) (m : StraightPiece n → ℝ) (positive : ∀ p ∈ P, 0 < m p) :
    ChartNetwork n (endpoints P) (boundedPieces P) (rayPieces P) where
  pos := Subtype.val
  line j := ((piece P) j).line (unit _ (piece_mem P j))
  weight j := m (piece P j)
  weight_pos j := positive _ (piece_mem P j)
  start j := ⟨(piece P j).start,Finset.mem_biUnion.mpr ⟨_,piece_mem P j,StraightPiece.mem_end_start _⟩⟩
  finish s := ⟨s.val.point s.val.length,Finset.mem_biUnion.mpr ⟨_,(Finset.mem_filter.mp s.property).1,StraightPiece.mem_end_stop _⟩⟩
  lo j := (piece P j).offset
  hi s := s.val.offset+s.val.length
  ordered s := by
    change s.val.offset ≤ s.val.offset+s.val.length
    apply le_add_of_nonneg_right
    rcases s with ⟨p,h⟩
    cases p with
    | segment x d l hl => exact hl
    | ray x d => exact le_rfl
  initial j := by simpa [StraightPiece.point] using (piece P j).line_point (unit _ (piece_mem P j)) 0
  final s := s.val.line_point (unit _ (piece_mem P (.inl s))) s.val.length

variable (unit : ∀ p ∈ P, ‖p.axis‖ = 1) (m : StraightPiece n → ℝ) (positive : ∀ p ∈ P, 0 < m p)

theorem fromPieces_strict (positiveLength : ∀ p ∈ P, p.bounded = true → 0 < p.length)
    (s : boundedPieces P) : (fromPieces P unit m positive).lo (.inl s) < (fromPieces P unit m positive).hi s :=
  lt_add_of_pos_right _ (positiveLength _ (Finset.mem_filter.mp s.property).1 (Finset.mem_filter.mp s.property).2)

theorem fromPieces_straight (j : PieceIndex P) :
    (fromPieces P unit m positive).straight j = piece P j := by
  cases j with
  | inl s =>
    rcases s with ⟨p,hp⟩
    cases p with
    | segment x d l hl =>
      simp [fromPieces,straight,piece,StraightPiece.line,StraightPiece.start,StraightPiece.axis,StraightPiece.length]
    | ray x d => simp [boundedPieces,StraightPiece.bounded] at hp
  | inr r =>
    rcases r with ⟨p,hp⟩
    cases p with
    | segment x d l hl => simp [rayPieces,StraightPiece.bounded] at hp
    | ray x d => rfl

theorem fromPieces_pos_injective : Function.Injective (fromPieces P unit m positive).pos := Subtype.val_injective

theorem fromPieces_covered (v : endpoints P) :
    ∃ j, (fromPieces P unit m positive).touches j v := by
  let G := fromPieces P unit m positive
  obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp v.property
  obtain ⟨j,rfl⟩ := piece_surjective P p hp
  have he : v.val ∈ (G.straight j).ends := by rw [fromPieces_straight];exact (StraightPiece.endSet_mem _ _).mp hx
  obtain ⟨w,hw,eq⟩ := G.touches_of_end he
  exact ⟨j,(show w = v from Subtype.ext eq) ▸ hw⟩

end ChartNetwork
end AFStability.Graph
