import AFStability.GraphVertexIncidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Classification of one-dimensional closed faces in the actual chart
subdivision as bounded segments, rays, or two rays forming a full line. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
open scoped Pointwise
variable {n : ℕ}

private theorem closed_interval_types {T : Set ℝ} (hn : T.Nonempty) (hc : IsClosed T)
    (between : ∀ a ∈ T, ∀ b ∈ T, Icc a b ⊆ T) :
    (∃ a b, a ≤ b ∧ T = Icc a b) ∨ (∃ a, T = Ici a) ∨ (∃ b, T = Iic b) ∨ T = univ := by
  by_cases lo : BddBelow T <;> by_cases hi : BddAbove T
  · have a := hc.csInf_mem hn lo
    have b := hc.csSup_mem hn hi
    exact Or.inl ⟨_,_,csInf_le lo b,Subset.antisymm (fun _ hx => ⟨csInf_le lo hx,le_csSup hi hx⟩)
      (between _ a _ b)⟩
  · refine Or.inr (Or.inl ⟨sInf T,Subset.antisymm (fun _ hx => csInf_le lo hx) ?_⟩)
    intro x hx
    obtain ⟨b,hb,hxb⟩ := not_bddAbove_iff.mp hi x
    exact between _ (hc.csInf_mem hn lo) _ hb ⟨hx,hxb.le⟩
  · refine Or.inr (Or.inr (Or.inl ⟨sSup T,Subset.antisymm (fun _ hx => le_csSup hi hx) ?_⟩))
    intro x hx
    obtain ⟨a,ha,hax⟩ := not_bddBelow_iff.mp lo x
    exact between _ ha _ (hc.csSup_mem hn hi) ⟨hax.le,hx⟩
  · right; right; right
    apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha,hax⟩ := not_bddBelow_iff.mp lo x
    obtain ⟨b,hb,hxb⟩ := not_bddAbove_iff.mp hi x
    exact between _ ha _ hb ⟨hax.le,hxb.le⟩

/-- The two rays in the full-line case are subdivided at its closest point to
zero. For the other cases the listed finite endpoints belong to the face. -/
inductive LineShape (A : Set (Space n)) : Prop where
  | segment (x d : Space n) (l : ℝ) (hd : ‖d‖ = 1) (hl : 0 < l)
      (carrier : A = (StraightPiece.segment x d l hl.le).carrier)
  | ray (x d : Space n) (hd : ‖d‖ = 1) (carrier : A = (StraightPiece.ray x d).carrier)
  | line (x d : Space n) (hd : ‖d‖ = 1) (perpendicular : inner ℝ x d = 0)
      (carrier : A = (StraightPiece.ray x d).carrier ∪ (StraightPiece.ray x (-d)).carrier)

/-- In a Euclidean affine line the classification reduces to closed order
intervals in the arclength parameter. -/
theorem lineShape_of_finrank_one {A : Set (Space n)} (hn : A.Nonempty) (hc : IsClosed A)
    (cv : Convex ℝ A) (rank : Module.finrank ℝ (Submodule.span ℝ (A-A)) = 1) : LineShape A := by
  classical
  let D := Submodule.span ℝ (A-A)
  obtain ⟨x,hx⟩ := hn
  haveI : Nontrivial D := Module.nontrivial_of_finrank_pos (by rw [show Module.finrank ℝ D = 1 from rank]; decide)
  obtain ⟨d₀,hd₀⟩ := exists_ne (0 : D)
  let d := ‖d₀.val‖⁻¹ • d₀.val
  have hnorm₀ : ‖d₀.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hd₀ (Subtype.ext h))
  have unit : ‖d‖ = 1 := by simp [d,norm_smul,hnorm₀]
  have dmem : d ∈ D := D.smul_mem _ d₀.property
  let p := x - inner ℝ x d • d
  let line (t : ℝ) := p+t•d
  let T := line ⁻¹' A
  have per : inner ℝ p d = 0 := by simp [p,inner_sub_left,real_inner_smul_left,unit]
  have full : A = line '' T := by
    apply Subset.antisymm _ (image_preimage_subset _ _)
    intro y hy
    have diff : y-x ∈ D := Submodule.subset_span ⟨y,hy,x,hx,rfl⟩
    have dnon : (⟨d,dmem⟩ : D) ≠ 0 := by
      intro h; have he := congrArg (fun z : D => ‖z.val‖) h; simp [unit] at he
    obtain ⟨s,hs⟩ := exists_smul_eq_of_finrank_eq_one rank dnon (⟨y-x,diff⟩ : D)
    have hs' : s • d = y-x := congrArg Subtype.val hs
    have he : line (inner ℝ x d+s) = y := by unfold line; dsimp [p]; rw [add_smul,hs']; abel
    exact ⟨_,show line _ ∈ A from he.symm ▸ hy,he⟩
  have hnT : T.Nonempty := by have := full ▸ hx; obtain ⟨t,ht,_⟩ := this; exact ⟨t,ht⟩
  have hclosed : IsClosed T := hc.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hconv : Convex ℝ T := by
    intro a ha b hb s t hs ht hst
    have h := cv ha hb hs ht hst
    change line (s*a+t*b) ∈ A
    have eq : line (s*a+t*b) = s•line a+t•line b := by
      unfold line; simp only [smul_add,add_smul,mul_smul]; rw [add_add_add_comm,←add_smul,hst,one_smul]
    exact eq ▸ h
  have between (a) (ha : a ∈ T) (b) (hb : b ∈ T) : Icc a b ⊆ T := hconv.ordConnected.out ha hb
  obtain ⟨a,b,hab,he⟩ | ⟨a,he⟩ | ⟨b,he⟩ | he := closed_interval_types hnT hclosed between
  · have hpos : a < b := by
      apply lt_of_le_of_ne hab
      rintro rfl
      have sing : A = {line a} := by rw [full,he,Icc_self,image_singleton]
      have hzero : Submodule.span ℝ (A-A) = ⊥ := by simp [sing]
      rw [hzero] at rank; simp at rank
    refine .segment (line a) d (b-a) unit (sub_pos.mpr hpos) ?_
    rw [full,he]
    ext y; constructor
    · rintro ⟨t,ht,rfl⟩; refine ⟨t-a,⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩,?_⟩
      unfold line; module
    · rintro ⟨t,ht,rfl⟩; refine ⟨a+t,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      unfold line; module
  · refine .ray (line a) d unit ?_
    rw [full,he]
    ext y; constructor
    · rintro ⟨t,ht,rfl⟩; refine ⟨t-a,mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp ht)),?_⟩; unfold line; module
    · rintro ⟨t,ht,rfl⟩; refine ⟨a+t,mem_Ici.mpr (le_add_of_nonneg_right (mem_Ici.mp ht)),?_⟩; unfold line; module
  · refine .ray (line b) (-d) (by simpa using unit) ?_
    rw [full,he]
    ext y; constructor
    · rintro ⟨t,ht,rfl⟩; refine ⟨b-t,mem_Ici.mpr (sub_nonneg.mpr (mem_Iic.mp ht)),?_⟩; unfold line; module
    · rintro ⟨t,ht,rfl⟩; refine ⟨b-t,mem_Iic.mpr (sub_le_self _ (mem_Ici.mp ht)),?_⟩; unfold line; module
  · refine .line p d unit per ?_
    rw [full,he]
    ext y; constructor
    · rintro ⟨t,_,rfl⟩
      obtain ht | ht := le_total 0 t
      · exact Or.inl ⟨t,ht,rfl⟩
      · exact Or.inr ⟨-t,neg_nonneg.mpr ht,by simp [line]⟩
    · rintro (⟨t,_,rfl⟩ | ⟨t,_,rfl⟩)
      · exact ⟨t,mem_univ _,rfl⟩
      · exact ⟨-t,mem_univ _,by simp [line]⟩

namespace PolytopeVertices
variable {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)

theorem chartFace_regular (W : Submodule ℝ (Space n)) (v : Space n)
    (A : ∀ j, Finset (↥(P.nodes j))) : IsClosed (P.chartFace W v A) ∧ Convex ℝ (P.chartFace W v A) := by
  let rows := chartFaceRows P A
  have eq : P.chartFace W v A = (W : Set (Space n)) ∩
      ⋂ r : ↥rows, {x : Space n | inner ℝ r.val x ≤ -inner ℝ r.val v} := by
    rw [P.chartFace_eq_loss]
    ext x; simp only [mem_inter_iff,mem_iInter,mem_setOf_eq,rowLoss_zero]
    apply and_congr_right (fun _ => ?_)
    constructor
    · intro h r
      have hh := h _ r.property
      rw [inner_add_right] at hh
      linarith
    · intro h r hr
      have hh := h ⟨r,hr⟩
      change inner ℝ r x ≤ -inner ℝ r v at hh
      rw [inner_add_right]; linarith
  rw [eq]
  exact ⟨W.closed_of_finiteDimensional.inter (isClosed_iInter fun _ => isClosed_le
    (continuous_const.inner continuous_id) continuous_const), W.convex.inter (convex_iInter fun r =>
    convex_halfSpace_le (innerSL ℝ r.val).toLinearMap.isLinear _)⟩

/-- The rank-one closed faces of the common polytopal fiber subdivision are
actual geometric segments or rays (including the full-line subdivision). -/
theorem chartFace_lineShape (W : Submodule ℝ (Space n)) (v : Space n)
    (A : ∀ j, Finset (↥(P.nodes j))) (hn : (P.chartFace W v A).Nonempty)
    (rank : Module.finrank ℝ (Submodule.span ℝ (P.chartFace W v A - P.chartFace W v A)) = 1) :
    LineShape (P.chartFace W v A) :=
  lineShape_of_finrank_one hn (P.chartFace_regular W v A).1 (P.chartFace_regular W v A).2 rank
end PolytopeVertices
end AFStability.Graph
