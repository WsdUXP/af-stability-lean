import AFPart2.Fan
import AFPart2.Stages
import AFPart2.Perturbation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The local AF step in Section 5 on actual exposed faces. Orthogonal
projection identifies an exposed affine hyperplane with its underlying
linear hyperplane before computing its mixed volume. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFPart2.Geometry
variable {n : ℕ}

/-- Exposed faces are allowed to have dimension strictly below n−1. -/
def exposedBody (K : Body n) (u : Dir n) : Body n where
  carrier := faceAt K u
  nonempty' := by
    obtain ⟨x,hx,he⟩ := exists_supportPoint K u
    exact ⟨x,hx,he⟩
  isCompact' := by
    apply K.isCompact'.inter_right
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  convex' := by
    intro x hx y hy a b ha hb hab
    refine ⟨K.convex hx.1 hy.1 ha hb hab, ?_⟩
    change inner ℝ (a • x + b • y) (u : Space n) = supportFn K u
    have ex : inner ℝ x (u : Space n) = supportFn K u := hx.2
    have ey : inner ℝ y (u : Space n) = supportFn K u := hy.2
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,ex,ey,
      ← add_mul,hab,one_mul]

def faceSpace (u : Dir n) : Submodule ℝ (Space n) := (ℝ ∙ (u : Space n))ᗮ

def projectedFace (K : Body n) (u : Dir n) : ConvexBody (faceSpace u) where
  carrier := (faceSpace u).orthogonalProjection '' (exposedBody K u).carrier
  nonempty' := (exposedBody K u).nonempty'.image _
  isCompact' := (exposedBody K u).isCompact'.image (faceSpace u).orthogonalProjection.continuous
  convex' := (exposedBody K u).convex.linear_image (faceSpace u).orthogonalProjection.toLinearMap

/-- Polarized face volume, extended linearly in two virtual arguments. When
`rest.length + 3 = n`, this is the mixed-volume formula for a facet atom. -/
def facePair (u : Dir n) (rest : List (Body n)) : Diagonal.Form (Virtual n) :=
  Finsupp.linearCombination ℝ (fun K : Body n => Finsupp.linearCombination ℝ (fun L : Body n =>
    polarization volume ((projectedFace K u).carrier :: (projectedFace L u).carrier ::
      rest.map fun X => (projectedFace X u).carrier)))

@[simp] theorem facePair_atom (u : Dir n) (rest : List (Body n)) (K L : Body n) :
    facePair u rest (atom K) (atom L) =
      polarization volume ((projectedFace K u).carrier :: (projectedFace L u).carrier ::
        rest.map fun X => (projectedFace X u).carrier) := by
  simp [facePair,atom]

theorem facePair_symm (u : Dir n) (rest : List (Body n)) (f g : Virtual n) :
    facePair u rest f g = facePair u rest g f := by
  have he : facePair u rest = (facePair u rest).flip := by
    apply Finsupp.lhom_ext
    intro K a
    apply Finsupp.lhom_ext
    intro L b
    change facePair u rest (Finsupp.single K a) (Finsupp.single L b) =
      facePair u rest (Finsupp.single L b) (Finsupp.single K a)
    simp [facePair,polarization_swap volume (projectedFace K u).carrier (projectedFace L u).carrier]
    ring
  exact congrArg (fun q : Diagonal.Form (Virtual n) => q f g) he

/-- Lower-dimensional ordinary AF on pairs of genuine exposed faces gives AF
on the entire virtual primitive space. The only descent assumption identifies
equal virtual support functions under the face pairing. -/
theorem primitive_face_from_body_AF (u : Dir n) (rest : List (Body n))
    (desc : ∀ v w, eval v = eval w → ∀ z, facePair u rest v z = facePair u rest w z)
    (hAF : ∀ X Y : Body n, facePair u rest (atom X) (atom X) * facePair u rest (atom Y) (atom Y)
      ≤ facePair u rest (atom X) (atom Y)^2)
    (T : Body n) (hT : 0 < facePair u rest (atom T) (atom T)) :
    Stability.PrimitiveAF (facePair u rest) (atom T) := by
  let A := facePair u rest
  let P := {z : Virtual n | ∃ K : Body n, eval z = supportFn K}
  have hpos (K : Body n) : atom K ∈ P := ⟨K,by simp⟩
  have hadd : ∀ x ∈ P, ∀ y ∈ P, x+y ∈ P := by
    rintro x ⟨K,hK⟩ y ⟨L,hL⟩
    exact ⟨K+L,by simp [hK,hL]⟩
  have hm : ∀ (t : ℝ), 0<t → ∀ x ∈ P, t • x ∈ P := by
    rintro t ht x ⟨K,hK⟩
    exact ⟨t • K,by simp [hK,supportFn_pos_smul ht.le]⟩
  have heq {x y v w : Virtual n} (h : eval x = eval y) (h' : eval v = eval w) : A x v = A y w :=
    (desc x y h v).trans ((facePair_symm u rest y v).trans
      ((desc v w h' y).trans (facePair_symm u rest w y)))
  have haf : ∀ x ∈ P, ∀ y ∈ P, A x x * A y y ≤ A x y^2 := by
    rintro x ⟨K,hK⟩ y ⟨L,hL⟩
    have hk : eval x = eval (atom K) := by simpa using hK
    have hl : eval y = eval (atom L) := by simpa using hL
    rw [heq hk hk,heq hl hl,heq hk hl]
    exact hAF K L
  intro z hz
  obtain ⟨K,L,hg⟩ := eval_is_difference z
  have he : eval z = eval (atom K - atom L) := by simpa using hg
  have h := AFPart2.af_virtual_difference A (facePair_symm u rest) P hadd hm haf
    (hpos T) (hpos K) (hpos L)
  rw [← heq he he,← heq he (rfl : eval (atom T) = _)] at h
  change A z (atom T) = 0 at hz
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at h
  exact nonpos_of_mul_nonpos_left h hT

/-- AF at positive-denominator faces, domination from the εR summand,
and signed vanishing at zero-mass faces. The assumptions are the
ordinary intrinsic positivity, primitive AF and virtual well-definedness of
face mixed volumes, and that c·h_R ± x are support functions for large c. -/
theorem faceEstimates (u : Dir n) (rest : List (Body n)) (R D : Body n)
    {ε : ℝ} (hε : 0 < ε) (x : Virtual n)
    (nonneg : ∀ K L : Body n, 0 ≤ facePair u rest (atom K) (atom L))
    (desc : ∀ v w, eval v = eval w → ∀ z, facePair u rest v z = facePair u rest w z)
    (pl : ∃ (c : ℝ) (U W : Body n),
      eval (c • atom R + x) = supportFn U ∧ eval (c • atom R - x) = supportFn W)
    (bodyAF : ∀ X Y : Body n, facePair u rest (atom X) (atom X) * facePair u rest (atom Y) (atom Y)
      ≤ facePair u rest (atom X) (atom Y)^2) :
    let A := facePair u rest
    let C := atom (D + ε • R)
    (ε * A (atom R) C ≤ A C C) ∧
    (0 < A C C → A x x * A C C ≤ A x C ^ 2) ∧
    (A (atom R) C = 0 → A x x ≤ 0) := by
  let A := facePair u rest
  have symm := facePair_symm u rest
  let C := atom (D+ε • R)
  let r := atom R
  have hC : eval C = eval (atom D + ε • r) := by
    simp [C,r,supportFn_pos_smul hε.le]
  have hex z : A C z = A (atom D) z + ε*A r z := by
    have h := desc _ _ hC z
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using h
  refine ⟨?_,?_,?_⟩
  · change ε*A r C ≤ A C C
    rw [hex]
    exact le_add_of_nonneg_left (nonneg D (D+ε • R))
  · intro h
    simpa only [mul_comm] using Stability.primitive_af_sq A C symm h (primitive_face_from_body_AF u rest desc bodyAF _ h) x
  · intro hzero
    change A r C = 0 at hzero
    have hrc : A C r = 0 := (symm _ _).trans hzero
    rw [hex] at hrc
    have hrr : A r r = 0 := by
      by_contra hn
      have hrr0 : 0 ≤ A r r := nonneg R R
      have hdr0 : 0 ≤ A (atom D) r := nonneg D R
      have hp := mul_pos hε (lt_of_le_of_ne hrr0 (Ne.symm hn))
      linarith
    obtain ⟨c,U,W,hU,hW⟩ := pl
    have hu := desc (c • r + x) (atom U) (by simpa [r] using hU) (c • r - x)
    have hw := desc (c • r - x) (atom W) (by simpa [r] using hW) (atom U)
    have hn : 0 ≤ A (c • r + x) (c • r - x) := by
      change 0 ≤ facePair u rest (c • r + x) (c • r - x)
      rw [hu,symm _ (c • r - x),hw]
      exact nonneg W U
    have hxr : A x r = A r x := symm _ _
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hrr,hxr,mul_zero,zero_add] at hn
    change A x x ≤ 0
    linarith

end AFPart2.Geometry
