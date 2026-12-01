import AFStability.GraphEquatorialReference
import AFStability.GraphNetworkDirections

/-! Reconstruction of the affine chart coordinates of every interior
point of the network's actual spherical arcs. The finite endpoint radius
and the marked recession directions then give the reference footprints. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ} {I : Type*} {V S R : I → Type*}
variable (G : ∀ i, ChartNetwork n (V i) (S i) (R i)) (v : I → Dir n)

private theorem from_angle {c x y : ℝ} (hc : 0 < c) (h : angle c x < angle c y) : x < y := by
  by_contra! h'
  exact h.not_ge (Real.arctan_mono (div_le_div_of_nonneg_right h' hc.le))

/-- The projective inverse exists throughout each open arc, including open
rays all the way up to their equatorial endpoint. -/
theorem networkDirections_interior (m : I → ℝ) (perp : ChartOrthogonality G v)
    (strict : ∀ i s, (G i).lo (.inl s) < (G i).hi s) (i : I) (j : S i ⊕ R i) {θ : ℝ}
    (inside : θ ∈ Ioo 0 ((networkDirections G v m perp strict).len ⟨i,j⟩)) :
    ∃ (x r : ℝ), (G i).lo j < x ∧ (∀ s, j = .inl s → x < (G i).hi s) ∧ 0 < r ∧
      ((networkDirections G v m perp strict).unitArc ⟨i,j⟩ θ).val =
        r • ((v i).val+((G i).line j).point x) := by
  let L := (G i).line j
  let a := (G i).initialAngle j
  let b := (G i).finalAngle j
  let t := θ+a
  have ha : a < t := by dsimp [t]; linarith [inside.1]
  have hb : t < b := by have H : θ < b-a := inside.2; dsimp [t]; linarith
  have minA : -(Real.pi/2) < a := Real.neg_pi_div_two_lt_arctan _
  have maxB : b ≤ Real.pi/2 := by
    cases j with
    | inl s => exact (Real.arctan_lt_pi_div_two _).le
    | inr _ => exact le_rfl
  let x := L.width*Real.tan t
  have ang : angle L.width x = t := by
    rw [angle,show x/L.width = Real.tan t by dsimp [x]; field_simp [L.width_pos.ne']]
    exact Real.arctan_tan (minA.trans ha) (hb.trans_le maxB)
  have hlo : (G i).lo j < x := from_angle L.width_pos (ang.symm ▸ ha : a < angle L.width x)
  refine ⟨x,(radius L.width x)⁻¹,hlo,?_,inv_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos L.width_pos) (sq_nonneg _))),?_⟩
  · intro s hs
    subst j
    apply from_angle L.width_pos
    rw [ang]
    exact hb
  · change (networkDirections G v m perp strict).arc ⟨i,j⟩ θ = _
    rw [networkDirections_arc]
    change circle (L.base (v i).val) L.axis t = _
    rw [←ang]
    simpa only [ChartLine.base,ChartLine.point,add_assoc] using circle_angle L.width_pos ((v i).val+L.origin) L.axis x

private theorem point_bound (L : ChartLine n) {a b x M : ℝ} (lo : a ≤ x) (hi : x ≤ b)
    (low : ‖L.point a‖ ≤ M) (high : ‖L.point b‖ ≤ M) : ‖L.point x‖ ≤ M := by
  have hm : 0 ≤ M := (norm_nonneg _).trans low
  have H := L.point_radius x
  by_cases hn : 0 ≤ x
  · have hs := pow_le_pow_left₀ hn hi 2
    have hh := pow_le_pow_left₀ (norm_nonneg _) high 2
    nlinarith only [H,L.point_radius b,hs,hh,hm,norm_nonneg (L.point x)]
  · have hs := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hn)) (neg_le_neg lo) 2
    have hh := pow_le_pow_left₀ (norm_nonneg _) low 2
    nlinarith only [H,L.point_radius a,hs,hh,hm,norm_nonneg (L.point x)]

theorem networkDirections_footprints (m : I → ℝ) (perp : ChartOrthogonality G v)
    (strict : ∀ i s, (G i).lo (.inl s) < (G i).hi s) (E : Submodule ℝ (Space n))
    (hv : ∀ i, (v i).val ∈ E) (U : Set (Dir n)) (M : ℝ)
    (origin : ∀ i j, ((G i).line j).origin ∈ Eᗮ) (axes : ∀ i j, ((G i).line j).axis ∈ Eᗮ)
    (bound : ∀ i j, ‖(G i).pos j‖ ≤ M)
    (marked : ∀ i (r : R i), ∃ u ∈ U, u.val = ((G i).line (.inr r)).axis) :
    (networkDirections G v m perp strict).ChartFootprints E U M := by
  rintro ⟨i,j⟩ _ θ hθ
  obtain ⟨x,r,lo,hi,hr,coord⟩ := networkDirections_interior G v m perp strict i j hθ
  have loc (j : S i ⊕ R i) (t : ℝ) : ((G i).line j).point t ∈ Eᗮ :=
    Eᗮ.add_mem (origin _ _) (Eᗮ.smul_mem t (axes _ _))
  have start (j : S i ⊕ R i) : ‖((G i).line j).point ((G i).lo j)‖ ≤ M := by rw [(G i).initial]; exact bound _ _
  cases j with
  | inl s =>
    let L := (G i).line (.inl s)
    have hHi : ‖L.point ((G i).hi s)‖ ≤ M := by rw [show L.point _ = _ from (G i).final s]; exact bound _ _
    have hb := point_bound L lo.le (hi s rfl).le (start _) hHi
    refine ⟨v i,L.point x,0,0,r,hv i,loc _ _,Eᗮ.zero_mem,hb,Or.inl rfl,le_rfl,hr,?_⟩
    simpa using coord
  | inr s =>
    let L := (G i).line (.inr s)
    let l := (G i).lo (.inr s)
    refine ⟨v i,L.point l,L.axis,x-l,r,hv i,loc _ _,axes _ _,start _,Or.inr (marked i s),sub_nonneg.mpr lo.le,hr,?_⟩
    rw [coord]
    congr 2
    change L.origin+x•L.axis = (L.origin+l•L.axis)+(x-l)•L.axis
    module

end AFStability.Graph
