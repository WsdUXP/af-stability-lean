import AFPart2.Fan
import Mathlib.Tactic.Positivity

/-! Uniform common refinements in the construction preceding the fifth-section
induction. The regular simplicial refinement theorem and the characterization
of simple polytopes by their normal fans are the two polyhedral inputs. -/
noncomputable section
namespace AFPart2.Geometry
open Set
open scoped Pointwise BigOperators
variable {n : ℕ}

theorem poly_add {K L : Body n} (h : isPoly K) (h' : isPoly L) : isPoly (K+L) := by
  classical
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := h'
  refine ⟨s+t,?_⟩
  change (K.carrier + L.carrier) = _
  rw [hs,ht,Finset.coe_add,convexHull_add]

theorem poly_smul {K : Body n} (h : isPoly K) (c : ℝ) : isPoly (c • K) := by
  classical
  obtain ⟨s,hs⟩ := h
  refine ⟨s.image (fun x => c • x),?_⟩
  change c • K.carrier = _
  simpa [Finset.coe_image, hs] using (convexHull_smul c (s : Set (Space n))).symm

theorem poly_zero : isPoly (0 : Body n) := by
  exact ⟨{0},by simp [show (0 : Body n).carrier = {0} from rfl]⟩

theorem refines_scale_both (K : Body n) {c : ℝ} (hc : 0 < c) :
    refines K (c • K) ∧ refines (c • K) K := by
  constructor
  · intro x hx
    exact ⟨c • x,⟨x,hx,rfl⟩,(normalsAt_pos_smul K x hc).symm.subset⟩
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨x,hx,(normalsAt_pos_smul K x hc).subset⟩

theorem refines_sum_self {K W : Body n} (h : refines K W) : refines K (W+K) := by
  intro x hx
  obtain ⟨w,hw,hsub⟩ := h x hx
  refine ⟨w+x,⟨w,hw,x,hx,rfl⟩,?_⟩
  rw [normalsAt_add hw hx]
  exact subset_inter hsub Subset.rfl

def Summand (K R : Body n) : Prop := ∃ L : Body n, R = K + L

private theorem sum_properties {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → Body n) (d : ι → ℝ) (hp : ∀ i ∈ s, isPoly (F i))
    (hz : ∀ i ∈ s, (0 : Space n) ∈ (F i).carrier)
    (hb : ∀ i ∈ s, ∀ x ∈ (F i).carrier, ‖x‖ ≤ d i) :
    isPoly (∑ i ∈ s, F i) ∧ (0 : Space n) ∈ (∑ i ∈ s, F i).carrier ∧
      ∀ x ∈ (∑ i ∈ s, F i).carrier, ‖x‖ ≤ ∑ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty => simpa using (show isPoly (0 : Body n) ∧ (0 : Space n) ∈ (0 : Body n).carrier ∧
        ∀ x ∈ (0 : Body n).carrier, ‖x‖ ≤ (0 : ℝ) from
          ⟨poly_zero,by exact Set.mem_singleton _,fun x hx => by
            have : x = 0 := hx
            simp [this]⟩)
  | @insert i s hi ih =>
    obtain ⟨pp,zz,bb⟩ := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hz j (Finset.mem_insert_of_mem hj)) (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hm := Finset.mem_insert_self i s
    simp only [Finset.sum_insert hi]
    refine ⟨poly_add (hp i hm) pp,⟨0,hz i hm,0,zz,zero_add 0⟩,?_⟩
    rintro x ⟨y,hy,z,hz',rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hb i hm y hy) (bb z hz'))

/-- The same lower radius and upper radius work at every index when the same
anchor and the same bounds d_i are used. The result includes actual Minkowski
summands, which are stronger information than normal-fan refinement alone. -/
theorem commonSimpleFan {ι : Type*} [Fintype ι] (F : ι → Body n) (anchor : Body n)
    (d : ι → ℝ) (ρ A : ℝ) (ha : isPoly anchor)
    (hin : Metric.closedBall (0 : Space n) ρ ⊆ anchor.carrier)
    (hout : ∀ x ∈ anchor.carrier, ‖x‖ ≤ A)
    (hF : ∀ i, isPoly (F i)) (h0 : ∀ i, (0 : Space n) ∈ (F i).carrier)
    (hd : ∀ i x, x ∈ (F i).carrier → ‖x‖ ≤ d i)
    (regular : ∀ W : Body n, isPoly W → ∃ Q : Body n, simple Q ∧
      (0 : Space n) ∈ Q.carrier ∧ refines Q W)
    (simple_fan : ∀ K L : Body n, isPoly K → simple L → refines K L → refines L K → simple K) :
    ∃ R : Body n, simple R ∧ Metric.closedBall (0 : Space n) ρ ⊆ R.carrier ∧
      (∀ x ∈ R.carrier, ‖x‖ ≤ A + (∑ i, d i) + 1) ∧
      ∀ i, Summand (F i) R ∧ refines R (F i) := by
  classical
  let V := ∑ i, F i
  let W := anchor + V
  obtain ⟨hp,hz,hsize⟩ := sum_properties Finset.univ F d (fun i _ => hF i)
    (fun i _ => h0 i) (fun i _ => hd i)
  have hW : isPoly W := poly_add ha hp
  obtain ⟨Q,hQ,hQ0,hfan⟩ := regular W hW
  obtain ⟨b,hb⟩ := Q.isCompact'.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let c : ℝ := (1 + |b|)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  let P := c • Q
  have hPc : isPoly P := poly_smul hQ.1 c
  obtain ⟨hQP,hPQ⟩ := refines_scale_both Q hc
  have hP : simple P := simple_fan _ _ hPc hQ hPQ hQP
  have hP0 : (0 : Space n) ∈ P.carrier := ⟨0,hQ0,smul_zero _⟩
  have hPsize (x) (hx : x ∈ P.carrier) : ‖x‖ ≤ 1 := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    change (1 + |b|)⁻¹ * ‖y‖ ≤ 1
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : ‖y‖ ≤ b := hb y hy
    linarith [le_abs_self b]
  let R := W + P
  have hPR : refines P R := refines_sum_self (refines_trans hPQ hfan)
  refine ⟨R, simple_fan _ P (poly_add hW hPc) hP (sum_refines_right W P) hPR,?_,?_,?_⟩
  · intro x hx
    exact ⟨x,⟨x,hin hx,0,hz,add_zero _⟩,0,hP0,add_zero _⟩
  · rintro x ⟨w,⟨y,hy,z,hz',rfl⟩,p,hp',rfl⟩
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hout y hy) (hsize z hz'))) (hPsize p hp'))
  · intro i
    let L := anchor + (∑ j ∈ Finset.univ.erase i, F j) + P
    have hh : R = F i + L := by
      change anchor + (∑ j, F j) + P = _
      rw [← Finset.add_sum_erase _ F (Finset.mem_univ i)]
      dsimp [L]
      abel
    exact ⟨⟨L,hh⟩,hh ▸ sum_refines_left (F i) L⟩

end AFPart2.Geometry
