import AFStability.GraphFiberConnectivity

/-! Passage from intersections of actual straight cells to adjacency of their
finite vertices. Geometric face incidence guarantees a shared finite vertex. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}
namespace StraightPiece

def start : StraightPiece n → Space n
  | .segment x _ _ _ | .ray x _ => x
def axis : StraightPiece n → Space n
  | .segment _ d _ _ | .ray _ d => d
def domain : StraightPiece n → Set ℝ
  | .segment _ _ l _ => Icc 0 l
  | .ray _ _ => Ici 0
def point (P : StraightPiece n) (t : ℝ) := P.start + t•P.axis
def ends : StraightPiece n → Set (Space n)
  | .segment x d l _ => {x,x+l•d}
  | .ray x _ => {x}

theorem carrier_as_image (P : StraightPiece n) : P.carrier = P.point '' P.domain := by cases P <;> rfl

theorem parameter (P : StraightPiece n) (unit : ‖P.axis‖ = 1) (t : ℝ) :
    inner ℝ (P.point t-P.start) P.axis = t := by simp [point,real_inner_smul_left,unit]

theorem continuous_point (P : StraightPiece n) : Continuous P.point :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem domain_closed (P : StraightPiece n) : IsClosed P.domain := by
  cases P with
  | segment _ _ _ _ => exact isClosed_Icc
  | ray _ _ => exact isClosed_Ici

theorem closed (P : StraightPiece n) (unit : ‖P.axis‖ = 1) : IsClosed P.carrier := by
  let t (x : Space n) := inner ℝ (x-P.start) P.axis
  have cont : Continuous t := (continuous_id.sub continuous_const).inner continuous_const
  have eq : P.carrier = t ⁻¹' P.domain ∩ {x | P.point (t x) = x} := by
    rw [carrier_as_image]
    ext x; constructor
    · rintro ⟨s,hs,rfl⟩
      simpa only [mem_inter_iff,mem_preimage,mem_setOf_eq,t,P.parameter unit] using And.intro hs (rfl : P.point s = P.point s)
    · rintro ⟨hs,he⟩; exact ⟨_,hs,he⟩
  rw [eq]
  exact (P.domain_closed.preimage cont).inter (isClosed_eq (P.continuous_point.comp cont) continuous_id)

/-- A nonempty closed subset of a segment or outward ray has an extreme
point at its least affine parameter. Convexity of the subset is unnecessary. -/
theorem min_extreme {A : Set (Space n)} (P : StraightPiece n) (unit : ‖P.axis‖ = 1)
    (incl : A ⊆ P.carrier) (hc : IsClosed A) (hn : A.Nonempty) : (A.extremePoints ℝ).Nonempty := by
  let T := P.domain ∩ P.point ⁻¹' A
  have hcT : IsClosed T := P.domain_closed.inter (hc.preimage P.continuous_point)
  have inside {x} (hx : x ∈ A) : ∃ t ∈ T, P.point t = x := by
    obtain ⟨t,ht,he⟩ := P.carrier_as_image ▸ incl hx
    exact ⟨t,⟨ht,show P.point t ∈ A from he.symm ▸ hx⟩,he⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨t,ht,_⟩ := inside hx
  have hnT : T.Nonempty := ⟨t,ht⟩
  have hb : BddBelow T := by
    refine ⟨0,fun r h => ?_⟩
    have h' := h.1
    cases P with
    | segment _ _ _ _ => exact h'.1
    | ray _ _ => exact h'
  let t₀ := sInf T
  have hm : t₀ ∈ T := hcT.csInf_mem hnT hb
  refine ⟨P.point t₀,mem_extremePoints_iff_left.mpr ⟨hm.2,?_⟩⟩
  rintro x hx y hy ⟨a,b,ha,hb',hab,hs⟩
  obtain ⟨s,hsT,rfl⟩ := inside hx
  obtain ⟨r,hrT,rfl⟩ := inside hy
  have he := congrArg (fun w : Space n => inner ℝ (w-P.start) P.axis) hs
  have hp (s : ℝ) : inner ℝ (P.point s) P.axis = inner ℝ P.start P.axis + s := by
    simp [point,inner_add_left,real_inner_smul_left,unit]
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,hp] at he
  have loc : t₀ ≤ s := csInf_le hb hsT
  have loc' : t₀ ≤ r := csInf_le hb hrT
  have hst : s = t₀ := by
    apply le_antisymm _ loc
    by_contra! hlt
    nlinarith only [he,hab,mul_pos ha (sub_pos.mpr hlt),mul_nonneg hb'.le (sub_nonneg.mpr loc'),
      congrArg (fun c : ℝ => c*(inner ℝ P.start P.axis + t₀)) hab]
  exact congrArg P.point hst

/-- Every extreme point of a straight segment or ray is a listed endpoint. -/
theorem extreme_ends (P : StraightPiece n) (unit : ‖P.axis‖ = 1) : P.carrier.extremePoints ℝ ⊆ P.ends := by
  rintro _ he
  obtain ⟨t,ht,rfl⟩ := P.carrier_as_image ▸ extremePoints_subset he
  by_contra hn
  have step : ∃ e > 0, t-e ∈ P.domain ∧ t+e ∈ P.domain := by
    cases P with
    | segment x d l hl =>
      change 0 ≤ t ∧ t ≤ l at ht
      have hl' : t ≠ l := fun h => hn (by simp [h,point,start,axis,ends])
      have ht' : t ≠ 0 := fun h => hn (by simp [h,point,start,axis,ends])
      let e := min t (l-t)
      have ep : 0 < e := lt_min (lt_of_le_of_ne ht.1 ht'.symm) (sub_pos.mpr (lt_of_le_of_ne ht.2 hl'))
      refine ⟨e,ep,⟨sub_nonneg.mpr (min_le_left _ _),by linarith [ht.2]⟩,⟨by linarith [ht.1],?_⟩⟩
      have := min_le_right t (l-t); dsimp [e]; linarith
    | ray x d =>
      change 0 ≤ t at ht
      have ht' : t ≠ 0 := fun h => hn (by simp [h,point,start,axis,ends])
      exact ⟨t,lt_of_le_of_ne ht ht'.symm,by show 0 ≤ t-t; linarith,by show 0 ≤ t+t; linarith⟩
  obtain ⟨e,ep,hlo,hhi⟩ := step
  have mem (s) (hs : s ∈ P.domain) : P.point s ∈ P.carrier := P.carrier_as_image ▸ mem_image_of_mem _ hs
  have mid : P.point t ∈ openSegment ℝ (P.point (t-e)) (P.point (t+e)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    unfold point; module
  have eq := (mem_extremePoints_iff_left.mp he).2 _ (mem _ hlo) _ (mem _ hhi) mid
  have ev := congrArg (fun x : Space n => inner ℝ (x-P.start) P.axis) eq
  simp only [P.parameter unit] at ev
  linarith

/-- Two closed chart cells meeting face-to-face share a listed endpoint.
This includes rays and does not require the joint cell to be bounded. -/
theorem common_endpoint {P Q : StraightPiece n} (hp : ‖P.axis‖ = 1) (hq : ‖Q.axis‖ = 1)
    (meet : (P.carrier ∩ Q.carrier).Nonempty)
    (faceP : IsExtreme ℝ P.carrier (P.carrier ∩ Q.carrier))
    (faceQ : IsExtreme ℝ Q.carrier (P.carrier ∩ Q.carrier)) :
    (P.ends ∩ Q.ends).Nonempty := by
  obtain ⟨x,hx⟩ := P.min_extreme hp inter_subset_left ((P.closed hp).inter (Q.closed hq)) meet
  exact ⟨x,P.extreme_ends hp (faceP.extremePoints_subset_extremePoints hx),
    Q.extreme_ends hq (faceQ.extremePoints_subset_extremePoints hx)⟩
end StraightPiece

end AFStability.Graph
