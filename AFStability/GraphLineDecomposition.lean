import AFStability.GraphNetworkOfPieces
import AFStability.GraphVertexBounds

/-! The finite list of pieces remembers the original face of each piece,
including the center and the opposite half of a split entire line. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
open scoped Classical Pointwise
variable {n : ℕ}

structure LineDecomposition (F : Set (Space n)) where
  pieces : Finset (StraightPiece n)
  card : pieces.card ≤ 2
  cover : F = ⋃ p ∈ pieces, p.carrier
  unit : ∀ p ∈ pieces, ‖p.axis‖ = 1
  strict : ∀ p ∈ pieces, p.bounded = true → 0 < p.length
  source : ∀ p ∈ pieces, F = p.carrier ∨ ∃ x d : Space n, p = .ray x d ∧ inner ℝ x d = 0 ∧
    F = p.carrier ∪ (StraightPiece.ray x (-d)).carrier

  open_unique : ∀ p ∈ pieces, ∀ q ∈ pieces, ∀ s ∈ interior p.domain, ∀ t ∈ interior q.domain,
    p.point s = q.point t → p = q

private theorem opposite_rays_disjoint (x d : Space n) (unit : ‖d‖ = 1) (s t : ℝ)
    (hs : s ∈ interior (StraightPiece.ray x d).domain) (ht : t ∈ interior (StraightPiece.ray x (-d)).domain) :
    (StraightPiece.ray x d).point s ≠ (StraightPiece.ray x (-d)).point t := by
  intro eq
  have hp : 0 < s := by simpa [StraightPiece.domain] using hs
  have hq : 0 < t := by simpa [StraightPiece.domain] using ht
  have he := congrArg (fun y : Space n => inner ℝ y d) eq
  simp [StraightPiece.point,StraightPiece.start,StraightPiece.axis,inner_add_left,real_inner_smul_left,unit] at he
  linarith

theorem LineShape.decomposable {F : Set (Space n)} (h : LineShape F) : Nonempty (LineDecomposition F) := by
  cases h with
  | segment x d l hd hl he =>
    let p : StraightPiece n := .segment x d l hl.le
    refine ⟨⟨{p},by simp,by simpa using he,?_,?_,?_,?_⟩⟩
    · intro s hs;rw [Finset.mem_singleton.mp hs];exact hd
    · intro s hs _;rw [Finset.mem_singleton.mp hs];exact hl
    · intro s hs;rw [Finset.mem_singleton.mp hs];exact Or.inl he
    · exact fun _ hp _ hq _ _ _ _ _ => (Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm
  | ray x d hd he =>
    let p : StraightPiece n := .ray x d
    refine ⟨⟨{p},by simp,by simpa using he,?_,?_,?_,?_⟩⟩
    · intro s hs;rw [Finset.mem_singleton.mp hs];exact hd
    · intro s hs h;rw [Finset.mem_singleton.mp hs] at h;contradiction
    · intro s hs;rw [Finset.mem_singleton.mp hs];exact Or.inl he
    · exact fun _ hp _ hq _ _ _ _ _ => (Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm
  | line x d hd hp he =>
    let p : StraightPiece n := .ray x d
    let q : StraightPiece n := .ray x (-d)
    refine ⟨⟨{p,q},(Finset.card_insert_le _ _).trans (by simp),by simpa using he,?_,?_,?_,?_⟩⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with eq | eq
      · rw [eq];exact hd
      · rw [Finset.mem_singleton.mp eq]; simpa [q,StraightPiece.axis] using hd
    · intro s hs h
      rcases Finset.mem_insert.mp hs with eq | eq
      · rw [eq] at h;contradiction
      · rw [Finset.mem_singleton.mp eq] at h;contradiction
    · intro s hs
      rcases Finset.mem_insert.mp hs with eq | eq
      · rw [eq]; exact Or.inr ⟨x,d,rfl,hp,he⟩
      · rw [Finset.mem_singleton.mp eq]
        exact Or.inr ⟨x,-d,rfl,by simp [hp],by simpa [q,union_comm] using he⟩
    · intro s hs t ht a ha b hb hit
      have hs' : s = p ∨ s = q := by simpa using hs
      have ht' : t = p ∨ t = q := by simpa using ht
      rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
      · rfl
      · exact (opposite_rays_disjoint x d hd a b ha hb hit).elim
      · exact (opposite_rays_disjoint x d hd b a hb ha hit.symm).elim
      · rfl

def LineShape.decompose {F : Set (Space n)} (h : LineShape F) : LineDecomposition F := h.decomposable.some

namespace StraightPiece

private theorem extreme_endpoint (p : StraightPiece n) (unit : ‖p.axis‖ = 1) {t : ℝ} (ht : t ∈ p.domain)
    (endpt : (∀ s ∈ p.domain, t ≤ s) ∨ ∀ s ∈ p.domain,s ≤ t) : p.point t ∈ p.carrier.extremePoints ℝ := by
  rw [p.carrier_as_image]
  apply mem_extremePoints_iff_left.mpr
  refine ⟨mem_image_of_mem _ ht,?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨r,hr,rfl⟩ ⟨a,b,ha,hb,hab,he⟩
  have q (s : ℝ) : inner ℝ (p.point s) p.axis = p.offset+s := by simp [offset,point,inner_add_left,real_inner_smul_left,unit]
  have h := congrArg (fun x : Space n => inner ℝ x p.axis) he
  simp only [inner_add_left,real_inner_smul_left,q] at h
  have eq : a*s+b*r = t := by nlinarith only [h,congrArg (fun c : ℝ => c*p.offset) hab]
  apply congrArg p.point
  rcases endpt with low | high
  · apply le_antisymm _ (low s hs)
    by_contra! hgt
    nlinarith only [eq,congrArg (fun c : ℝ => c*t) hab, mul_pos ha (sub_pos.mpr hgt), mul_nonneg hb.le (sub_nonneg.mpr (low r hr))]
  · apply le_antisymm (high s hs)
    by_contra! hlt
    nlinarith only [eq,congrArg (fun c : ℝ => c*t) hab, mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr (high r hr))]

theorem ends_extreme (p : StraightPiece n) (unit : ‖p.axis‖ = 1) : p.ends ⊆ p.carrier.extremePoints ℝ := by
  have h0 : (0 : ℝ) ∈ p.domain := by cases p with
    | segment x d l hl => exact ⟨le_rfl,hl⟩
    | ray x d => exact (le_refl (0:ℝ))
  have low := extreme_endpoint p unit h0 (Or.inl (fun s hs => by cases p with
    | segment x d l hl => exact hs.1
    | ray x d => exact hs))
  have base : p.start ∈ p.carrier.extremePoints ℝ := by simpa [point] using low
  intro x hx
  cases p with
  | segment y d l hl =>
    rcases hx with eq | eq
    · exact eq ▸ base
    · have hhi := extreme_endpoint (.segment y d l hl) unit (t:=l) ⟨hl,le_rfl⟩ (Or.inr (fun s hs => hs.2))
      exact (mem_singleton_iff.mp eq) ▸ hhi
  | ray y d => exact (mem_singleton_iff.mp hx) ▸ base

end StraightPiece

end AFStability.Graph
