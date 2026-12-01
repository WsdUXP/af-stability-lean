import AFPart2.FacetQuadrature
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Equal support functions determine equal convex bodies, including
lower-dimensional bodies. Consequently classical Minkowski linearity of the
exposed-face pairing on bodies gives its descent to virtual support functions. -/
noncomputable section
open Set
open scoped Pointwise
namespace AFPart2.Geometry
variable {n : ℕ}

/-- Testing support numbers on the unit sphere detects containment. -/
theorem body_le_of_supportFn_le {K L : Body n} (h : supportFn K ≤ supportFn L) : K ≤ L := by
  intro x hx
  by_contra hx'
  obtain ⟨f,c,hL,hx''⟩ := geometric_hahn_banach_closed_point L.convex L.isCompact'.isClosed hx'
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
  have hv (y : Space n) : inner ℝ v y = f y := InnerProductSpace.toDual_symm_apply
  obtain ⟨y,hy⟩ := L.nonempty'
  have hn : v ≠ 0 := by
    intro hz
    have h1 := hv y
    have h2 := hv x
    simp [hz] at h1 h2
    linarith [hL y hy]
  have hp := norm_pos_iff.mpr hn
  let u : Dir n := ⟨‖v‖⁻¹ • v, by simp [norm_smul,hp.ne']⟩
  have ht (y : Space n) : inner ℝ y (u : Space n) = ‖v‖⁻¹*f y := by
    change inner ℝ y (‖v‖⁻¹ • v) = _
    rw [real_inner_smul_right,real_inner_comm v y,hv]
  obtain ⟨z,hz,hm⟩ := exists_supportPoint L u
  have hle := (inner_le_supportFn K u hx).trans (h u)
  rw [← hm,ht,ht] at hle
  have hc := le_of_mul_le_mul_left hle (inv_pos.mpr hp)
  linarith [hL z hz]

theorem supportFn_injective (n : ℕ) : Function.Injective (@supportFn n) := by
  intro K L h
  exact le_antisymm (body_le_of_supportFn_le h.le) (body_le_of_supportFn_le h.ge)

/-- Every linear functional on the free formal space which is Minkowski
linear on genuine bodies depends only on the evaluated support function. -/
theorem desc_of_body_add_smul (B : Virtual n →ₗ[ℝ] ℝ)
    (addB : ∀ K L : Body n, B (atom (K+L)) = B (atom K) + B (atom L))
    (scaleB : ∀ (a : ℝ), 0 < a → ∀ K : Body n, B (atom (a • K)) = a * B (atom K))
    (v w : Virtual n) (hvw : eval v = eval w) : B v = B w := by
  have hzero : B (atom (0 : Body n)) = 0 := by
    have h := addB 0 0
    simp only [add_zero] at h
    linarith
  have split (x : Virtual n) : ∃ K L : Body n,
      eval x = supportFn K - supportFn L ∧ B x = B (atom K) - B (atom L) := by
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0,0,by simp,by simp⟩
    | add x y hx hy =>
      obtain ⟨K,L,he,hb⟩ := hx
      obtain ⟨M,N,hf,hc⟩ := hy
      exact ⟨K+M,L+N,by rw [map_add,he,hf,supportFn_add,supportFn_add]; abel,
        by rw [map_add,hb,hc,addB,addB]; abel⟩
    | single K a =>
      have hab : Finsupp.single K a = a • atom K := by simp [atom]
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · refine ⟨0,(-a) • K,?_,?_⟩
        · rw [hab,map_smul,eval_atom,supportFn_zero,supportFn_pos_smul (neg_nonneg.mpr ha.le)]
          simp
        · simp [hab,scaleB (-a) (neg_pos.mpr ha) K,hzero,smul_eq_mul]
      · exact ⟨0,0,by simp,by simp⟩
      · exact ⟨a • K,0,by simp [hab,supportFn_pos_smul ha.le],by simp [hab,scaleB a ha,hzero,smul_eq_mul]⟩
  obtain ⟨K,L,he,hb⟩ := split (v-w)
  have heq : supportFn K = supportFn L := sub_eq_zero.mp (by simpa [hvw] using he.symm)
  rw [supportFn_injective _ heq,sub_self,map_sub] at hb
  exact sub_eq_zero.mp hb

/-- Ordinary exposed faces commute with Minkowski addition. -/
theorem exposedBody_add (K L : Body n) (u : Dir n) :
    exposedBody (K+L) u = exposedBody K u + exposedBody L u := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := (show x ∈ (K.carrier + L.carrier) from hx)
    rw [normalsAt_add hy hz] at hn
    exact ⟨y,⟨hy,hn.1⟩,z,⟨hz,hn.2⟩,rfl⟩
  · rintro ⟨y,⟨hy,hyn⟩,z,⟨hz,hzn⟩,rfl⟩
    exact ⟨Set.add_mem_add hy hz,(normalsAt_add hy hz).symm ▸ ⟨hyn,hzn⟩⟩

/-- Ordinary exposed faces commute with every positive dilation. -/
theorem exposedBody_smul (K : Body n) (u : Dir n) {a : ℝ} (ha : 0 < a) :
    exposedBody (a • K) u = a • exposedBody K u := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨y,hy,rfl⟩ := (show x ∈ (a • K.carrier) from hx)
    rw [normalsAt_pos_smul K y ha] at hn
    exact ⟨y,⟨hy,hn⟩,rfl⟩
  · rintro ⟨y,⟨hy,hn⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,(normalsAt_pos_smul K y ha).symm ▸ hn⟩

theorem projectedFace_add (K L : Body n) (u : Dir n) :
    projectedFace (K+L) u = projectedFace K u + projectedFace L u := by
  apply ConvexBody.ext
  change _ '' (exposedBody (K+L) u).carrier = _
  rw [exposedBody_add]
  exact Set.image_add _

theorem projectedFace_smul (K : Body n) (u : Dir n) {a : ℝ} (ha : 0 < a) :
    projectedFace (a • K) u = a • projectedFace K u := by
  apply ConvexBody.ext
  change _ '' (exposedBody (a•K) u).carrier = _
  rw [exposedBody_smul K u ha]
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,by simp⟩
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,by simp⟩

/-- Every use of local virtual descent in the face computation follows from
classical Minkowski linearity tested on actual projected faces. -/
theorem face_desc_of_add_smul (u : Dir n) (rest : List (Body n))
    (addB : ∀ K L Z : Body n, facePair u rest (atom (K+L)) (atom Z) =
      facePair u rest (atom K) (atom Z) + facePair u rest (atom L) (atom Z))
    (scaleB : ∀ (a : ℝ), 0<a → ∀ K Z : Body n, facePair u rest (atom (a•K)) (atom Z) =
      a * facePair u rest (atom K) (atom Z))
    (v w : Virtual n) (h : eval v = eval w) (z : Virtual n) :
    facePair u rest v z = facePair u rest w z := by
  have hatom (Z : Body n) : facePair u rest v (atom Z) = facePair u rest w (atom Z) :=
    desc_of_body_add_smul ((facePair u rest).flip (atom Z)) (fun K L => addB K L Z)
      (fun a ha K => scaleB a ha K Z) v w h
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single Z a =>
    have he : Finsupp.single Z a = a • atom Z := by simp [atom]
    simp [he,hatom]

end AFPart2.Geometry
