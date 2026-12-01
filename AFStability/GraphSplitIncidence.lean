import AFStability.GraphLabelledPieces

/-! Face incidence persists when a whole affine line is split into the two
rays with common endpoint at the perpendicular foot. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

namespace LineDecomposition
private def full (x d : Space n) := (StraightPiece.ray x d).carrier ∪ (StraightPiece.ray x (-d)).carrier

private theorem mem_full {x d y : Space n} : y ∈ full x d ↔ ∃ t : ℝ, x+t•d=y := by
  constructor
  · rintro (⟨t,_,rfl⟩|⟨t,_,rfl⟩)
    · exact ⟨t,rfl⟩
    · exact ⟨-t,by simp⟩
  · rintro ⟨t,rfl⟩
    by_cases h : 0 ≤ t
    · exact Or.inl ⟨t,h,rfl⟩
    · exact Or.inr ⟨-t,neg_nonneg.mpr (le_of_not_ge h),by simp⟩

private theorem full_included {x d : Space n} {F : Set (Space n)}
    (face : IsExtreme ℝ (full x d) (full x d ∩ F)) (meet : (full x d ∩ F).Nonempty) : full x d ⊆ F := by
  obtain ⟨a,ha,hF⟩ := meet
  obtain ⟨t,rfl⟩ := mem_full.mp ha
  intro b hb
  obtain ⟨s,rfl⟩ := mem_full.mp hb
  have hm : x+t•d ∈ openSegment ℝ (x+s•d) (x+(2*t-s)•d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩; module
  exact (face.2 hb (mem_full.mpr ⟨_,rfl⟩) ⟨ha,hF⟩ hm).2

private theorem full_not_in_piece (p : StraightPiece n) (unit : ‖p.axis‖=1) (x d : Space n) (hd : ‖d‖=1) :
    ¬ full x d ⊆ p.carrier := by
  intro sub
  have closed : IsClosed (full x d) := ((StraightPiece.ray x d).closed hd).union
    ((StraightPiece.ray x (-d)).closed (by simpa [StraightPiece.axis] using hd))
  obtain ⟨y,hy⟩ := p.min_extreme unit sub closed ⟨_,mem_full.mpr ⟨0,rfl⟩⟩
  obtain ⟨t,rfl⟩ := mem_full.mp (extremePoints_subset hy)
  have hm : x+t•d ∈ openSegment ℝ (x+(t-1)•d) (x+(t+1)•d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩; module
  have eq := (mem_extremePoints_iff_left.mp hy).2 _ (mem_full.mpr ⟨_,rfl⟩) _ (mem_full.mpr ⟨_,rfl⟩) hm
  have e := congrArg (fun w : Space n => inner ℝ w d) eq
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd,one_pow,mul_one] at e
  linarith

private theorem foot_unique {x d y e : Space n} (hd : ‖d‖=1) (he : ‖e‖=1)
    (hx : inner ℝ x d=0) (hy : inner ℝ y e=0)
    (y_on : y ∈ full x d) (x_on : x ∈ full y e) : x=y := by
  obtain ⟨s,hs⟩ := mem_full.mp y_on
  obtain ⟨t,ht⟩ := mem_full.mp x_on
  have sq {p q : Space n} (h : inner ℝ p q=0) (hn : ‖q‖=1) (r : ℝ) :
      ‖p+r•q‖^2 = ‖p‖^2+r^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,h,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs];ring
  have h1 := sq hx hd s;rw [hs] at h1
  have h2 := sq hy he t;rw [ht] at h2
  have zs : s=0 := by nlinarith [sq_nonneg t]
  simpa [zs] using hs

set_option maxHeartbeats 600000 in
theorem common_endpoint {F G : Set (Space n)} (D : LineDecomposition F) (D' : LineDecomposition G)
    {p q : StraightPiece n} (hp : p ∈ D.pieces) (hq : q ∈ D'.pieces)
    (face : IsExtreme ℝ F (F∩G)) (face' : IsExtreme ℝ G (G∩F))
    (meet : (p.carrier ∩ q.carrier).Nonempty) : ∃ x, x ∈ p.ends ∧ x ∈ q.ends := by
  obtain ⟨z,hz,hz'⟩ := meet
  have fg : (F ∩ G).Nonempty := ⟨z,D.subface hp hz,D'.subface hq hz'⟩
  have gf : (G ∩ F).Nonempty := ⟨z,D'.subface hq hz',D.subface hp hz⟩
  rcases D.source _ hp with raw | ⟨x,d,rfl,hx,split⟩
  · rcases D'.source _ hq with raw' | ⟨y,e,rfl,hy,split'⟩
    · rw [raw,raw'] at face face'
      exact StraightPiece.common_endpoint (D.unit _ hp) (D'.unit _ hq) ⟨z,hz,hz'⟩ face (by rw [inter_comm];exact face')
    · rw [raw,split'] at face' gf
      exact (full_not_in_piece p (D.unit p hp) y e (D'.unit (.ray y e) hq) (full_included (x:=y) (d:=e) face' gf)).elim
  · rcases D'.source _ hq with raw' | ⟨y,e,rfl,hy,split'⟩
    · rw [split,raw'] at face fg
      exact (full_not_in_piece q (D'.unit q hq) x d (D.unit (.ray x d) hp) (full_included (x:=x) (d:=d) face fg)).elim
    · rw [split,split'] at face fg face' gf
      have pt (u l : Space n) : u ∈ full u l := mem_full.mpr ⟨0,by simp⟩
      have eq := foot_unique (x:=x) (y:=y) (d:=d) (e:=e) (D.unit (.ray x d) hp) (D'.unit (.ray y e) hq) hx hy
        (full_included (x:=y) (d:=e) face' gf (pt y e)) (full_included (x:=x) (d:=d) face fg (pt x d))
      exact ⟨x,rfl,eq⟩
end LineDecomposition

namespace PolytopeVertices.LabelledPieces
variable {J : Type*} [Fintype J] {C : J → Body n} {P : PolytopeVertices C}
variable {W : Submodule ℝ (Space n)} {v : Dir n} {labels : Finset P.FaceLabel}
variable (Q : P.LabelledPieces W v labels)

theorem common_endpoint {p q : StraightPiece n} (hp : p∈Q.pieces) (hq : q∈Q.pieces)
    (meet : (p.carrier ∩ q.carrier).Nonempty) : ∃ x, x ∈ p.ends ∧ x ∈ q.ends := by
  obtain ⟨A,hA⟩ := Q.provenance hp
  obtain ⟨B,hB⟩ := Q.provenance hq
  have populated (a : labels) (j : J) : (a.val j).Nonempty := by
    obtain ⟨x,_,eq⟩ := (Q.realized a.val a.property).1
    obtain ⟨t,ht,hmax,_⟩ := P.maxEq j (v.val+x)
    rw [eq];exact ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmax⟩⟩
  exact (Q.cell A).common_endpoint (Q.cell B) hA hB
    (P.chartFace_inter_isExtreme W v.val A.val B.val (populated A))
    (P.chartFace_inter_isExtreme W v.val B.val A.val (populated B)) meet

theorem connected_vertices (chosen : Finset (StraightPiece n)) (sub : chosen ⊆ Q.pieces)
    (m : StraightPiece n → ℝ) (pos : ∀ p∈chosen,0 < m p)
    (connected : (pieceGraph (ChartNetwork.fromPieces chosen (fun _ hp => Q.unit (sub hp)) m pos).straight).Connected) :
    (ChartNetwork.fromPieces chosen (fun _ hp => Q.unit (sub hp)) m pos).vertices.Connected := by
  let G := ChartNetwork.fromPieces chosen (fun _ hp => Q.unit (sub hp)) m pos
  apply G.connected_vertices_of_common (ChartNetwork.fromPieces_pos_injective ..)
    (ChartNetwork.fromPieces_covered chosen _ m pos) _ connected
  intro e f meet
  simp only [G,ChartNetwork.fromPieces_straight] at meet ⊢
  exact Q.common_endpoint (sub (ChartNetwork.piece_mem _ e)) (sub (ChartNetwork.piece_mem _ f)) meet
end PolytopeVertices.LabelledPieces
end AFStability.Graph
