import AFPart2.FaceEstimates
import AFPart2.FanLifting
import AFPart2.ReferenceSlots
import AFPart2.Terminal

/-! Identification of the adjacent-stage sums with mixed volumes. The only
facet identity used below is the intrinsic exposed-face volume formula for
polytopes on a common fan. One does not need to assume atomic identities
separately for the Euler measure, the two diagonal energies or the shared
positive measure. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFPart2.Geometry.Stages
open Geometry
variable {k n : ℕ}

/-- All remaining slots of the face mixed volume, in their inherited order. -/
def remainingRefs (C : Refs k) (b : Fin k) : List (Body (k+2)) :=
  ((Finset.univ.erase b).sort (· ≤ ·)).map C

/-- Swapping a convex test with a reference slot works for any virtual
second argument, by the symmetry of the concrete polarization. -/
theorem Q_exchange (D : Refs k) (b : Fin k) (X : Body (k+2)) (v : V k) :
    Q D (atom X) v = Q (Function.update D b X) (atom (D b)) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single K a =>
    have he : Finsupp.single K a = a • atom K := by simp [atom]
    simp [he,Q,mv_exchange_ref D X K b]

/-- Scalar swap field in `Stages.Step`. -/
theorem Q_exchange_adjacent (D : Refs k) (b : Fin k) (X : Body (k+2)) (v : V k) :
    Q D v (atom X) = Q (Function.update D b X) v (atom (D b)) := by
  rw [Q_symm D, Q_exchange, Q_symm (Function.update D b X)]

/-- A uniform convexification for both signs of a PL virtual body. -/
theorem twoSidedPL {R : Body (k+2)} (G : NormalConeGenerators R) (x : V k)
    (hx : PL R (eval x)) :
    ∃ (c : ℝ) (U W : Body (k+2)),
      eval (c • atom R + x) = supportFn U ∧ eval (c • atom R - x) = supportFn W := by
  obtain ⟨A,a,_,ha,hA⟩ := liftPL_on_generated_fan G (eval x) hx
  have hneg : PL R (-(eval x)) := by simpa using pl_smul (-1:ℝ) hx
  obtain ⟨B,b,_,hb,hB⟩ := liftPL_on_generated_fan G (-(eval x)) hneg
  refine ⟨a+b, A+b•R, B+a•R, ?_, ?_⟩
  · ext u
    simp only [map_add,map_smul,eval_atom,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      supportFn_add,supportFn_pos_smul hb, hA u]
    ring
  · ext u
    have hh := hB u
    simp only [Pi.neg_apply] at hh
    simp only [map_sub,map_smul,eval_atom,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      supportFn_add,supportFn_pos_smul ha]
    linarith

/-- The atom formula for polytopal mixed area measures, on one explicit
common fan. The integrand `X` is unrestricted. -/
def FaceQuadrature (F : Fan k) (j : ℕ) (D : Refs k) (b : Fin k) : Prop :=
  ∀ X : Body (k+2), ∀ v z : V k, PL (F.R j) (eval v) → PL (F.R j) (eval z) →
    Q (Function.update D b X) v z = ∑ i, supportFn X (F.u j i) *
      facePair (F.u j i) (remainingRefs D b) v z

/-- Move a virtual test into the integration slot. The two face arguments
stay PL, while the test can be any virtual convex body. -/
theorem FaceQuadrature.test {F : Fan k} {j : ℕ} {D : Refs k} {b : Fin k}
    (q : FaceQuadrature F j D b) (Z : Body (k+2)) (hz : PL (F.R j) (supportFn Z))
    (v : V k) (hv : PL (F.R j) (eval v)) (x : V k) :
    Q (Function.update D b Z) x v = ∑ i, F.ev j x i *
      facePair (F.u j i) (remainingRefs D b) (atom Z) v := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul,Finset.sum_add_distrib,hx,hy]
  | single X a =>
    have hx : Finsupp.single X a = a • atom X := by simp [atom]
    have h := Q_exchange (Function.update D b Z) b X v
    simp only [Function.update_idem,Function.update_self] at h
    rw [q X (atom Z) v (by simpa using hz) hv] at h
    have he i : F.ev j (atom X) i = supportFn X (F.u j i) := by simp [Fan.ev]
    simp only [hx,map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,he,h,Finset.mul_sum,mul_assoc]

/-- A single fan interpolation basis test extracts the actual face atom. -/
theorem FaceQuadrature.atom {F : Fan k} {j : ℕ} {D : Refs k} {b : Fin k}
    (q : FaceQuadrature F j D b) (Z : Body (k+2)) (hz : PL (F.R j) (supportFn Z))
    (v : V k) (hv : PL (F.R j) (eval v)) (i : Fin (F.N j)) :
    Q (Function.update D b Z) (F.L j (Pi.single i 1)) v =
      facePair (F.u j i) (remainingRefs D b) (atom Z) v := by
  rw [q.test Z hz v hv]
  have he a : F.ev j (F.L j (Pi.single i 1)) a = (Pi.single i 1 : Fin (F.N j) → ℝ) a := F.interpolates j (Pi.single i 1) a
  simp [he,Pi.single_apply,ite_mul,Finset.sum_ite_eq']

/-- Any stage's reference weights, obtained by testing against the
coordinate cardinal functions of the fan. -/
theorem weight_of_area {F : Fan k} (S : Stage F) (j : ℕ) (i : Fin (F.N j)) :
    S.weight j i = Q (S.refs j) (F.L j (Pi.single i 1)) (atom (F.R j)) := by
  rw [S.area]
  have he a : F.ev j (F.L j (Pi.single i 1)) a = (Pi.single i 1 : Fin (F.N j) → ℝ) a := F.interpolates j (Pi.single i 1) a
  simp [he,Pi.single_apply,mul_ite,Finset.sum_ite_eq']



/-- Nonnegativity of the face form on genuine bodies and the two Minkowski
summands yield both domination bounds used by the backward induction. -/
theorem common_domination (u : Dir n) (rest : List (Body n)) (P R D : Body n)
    (hrP : ∃ U : Body n, R = P+U) (hrD : ∃ U : Body n, R = D+U)
    {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) {L : ℝ} (hL : 2 ≤ L)
    (positive : ∀ X Y : Body n, 0 ≤ facePair u rest (atom X) (atom Y))
    (desc : ∀ v w, eval v = eval w → ∀ z, facePair u rest v z = facePair u rest w z) :
    let A := facePair u rest
    let C := atom (D+ε • R)
    A (atom P) C ≤ A (atom R) C ∧ A (atom P) C ≤ L*A (atom R) (atom P) := by
  let A := facePair u rest
  let C := atom (D+ε • R)
  have smoothed z : A C z = A (atom D) z + ε*A (atom R) z := by
    have h : eval C = eval (atom D + ε • atom R) := by simp [C,supportFn_pos_smul he.le]
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using desc _ _ h z
  have mono (K : Body n) (hs : ∃ U : Body n, R = K+U) (T : Body n) :
      A (atom K) (atom T) ≤ A (atom R) (atom T) := by
    obtain ⟨U,hU⟩ := hs
    have h : eval (atom R) = eval (atom K+atom U) := by simp [hU]
    have hq := desc _ _ h (atom T)
    simp only [map_add,LinearMap.add_apply] at hq
    exact hq.symm ▸ le_add_of_nonneg_right (positive U T)
  refine ⟨mono P hrP _,?_⟩
  change A (atom P) C ≤ L * A (atom R) (atom P)
  rw [show A (atom P) C = A C (atom P) from facePair_symm _ _ _ _,smoothed]
  have ha := mono D hrD P
  have hr : 0 ≤ A (atom R) (atom P) := positive R P
  have hb := mul_le_mul_of_nonneg_right (show 1+ε ≤ L by linarith) hr
  linarith

/-- Geometric data for consecutive intermediate collections. The face law
is a single integration formula, evaluated with the intrinsic volumes of the
actual exposed faces, for all test bodies. Body AF and positivity are the
ordinary classical facts in the corresponding hyperplane. -/
structure FaceAssembly {F : Fan k} (old new : Stage F) (ε : ℕ → ℝ) where
  slot : Fin k
  D : ℕ → Body (k+2)
  update : ∀ j, new.refs j = Function.update (old.refs j) slot (D j + ε j • F.R j)
  epsilonPos : ∀ j, 0 < ε j
  epsilonUnit : ∀ j, ε j ≤ 1
  baseZero : ∀ j, 0 ∈ (old.refs j slot).carrier
  nested : ∀ j, old.refs j slot ≤ D j
  anchorSummand : ∀ j, ∃ U : Body (k+2), F.R j = old.refs j slot + U
  innerSummand : ∀ j, ∃ U : Body (k+2), F.R j = D j + U
  K : ℝ
  size : ∀ j i, supportFn (D j + ε j • F.R j) (F.u j i) ≤ K * F.h j i
  generators : ∀ j, NormalConeGenerators (F.R j)
  oldPL : ∀ j, PL (F.R j) (supportFn (old.refs j slot))
  newPL : ∀ j, PL (F.R j) (supportFn (D j + ε j • F.R j))
  liftPL : ∀ j v, PL (F.R j) (eval (F.L j v))
  quadrature : ∀ j, FaceQuadrature F j (old.refs j) slot
  facePos : ∀ j i (X Y : Body (k+2)), 0 ≤ facePair (F.u j i) (remainingRefs (old.refs j) slot)
    (atom X) (atom Y)
  intrinsicAF : ∀ j i (X Y : Body (k+2)),
    let A := facePair (F.u j i) (remainingRefs (old.refs j) slot)
    A (atom X) (atom X)*A (atom Y) (atom Y) ≤ A (atom X) (atom Y)^2
  descent : ∀ j i v w, eval v = eval w → ∀ z,
    facePair (F.u j i) (remainingRefs (old.refs j) slot) v z =
    facePair (F.u j i) (remainingRefs (old.refs j) slot) w z
  L : ℝ
  large : 2 ≤ L
  first : ∀ j x, Q (new.refs j) x (atom (old.refs j slot)) ^ 2 ≤ L *
    (Q (new.refs j) x (atom (F.R j)) ^ 2 + |Q (new.refs j) x x|)
  second : ∀ j x, Q (old.refs j) x (atom (F.R j)) ^ 2 ≤ L *
    (Q (old.refs j) x (atom (D j + ε j • F.R j)) ^ 2 + |Q (old.refs j) x x|)
  back : ∀ j x, Q (new.refs j) x (atom (F.R j)) ^ 2 ≤ L *
    (Q (new.refs j) x (atom (old.refs j slot)) ^ 2 + |Q (new.refs j) x x|)

/-- Assemble the actual stage operator from its face law, fan geometry and
ordinary AF. In particular all swapped, signed and shared area identities
and all zero-mass estimates in the transfer proofs are derived. -/
def FaceAssembly.step {F : Fan k} {old new : Stage F} {ε : ℕ → ℝ}
    (H : FaceAssembly old new ε) : Step old new ε := by
  let P j := old.refs j H.slot
  let Z j := H.D j + ε j • F.R j
  let A j i := facePair (F.u j i) (remainingRefs (old.refs j) H.slot)
  have self j : Function.update (old.refs j) H.slot (P j) = old.refs j := by
    simp [P]
  have hRp j : PL (F.R j) (eval (atom (F.R j))) := by
    simpa using supportFn_PL_of_refines (refines_refl (F.R j))
  have wo j i : old.weight j i = A j i (atom (P j)) (atom (F.R j)) := by
    have h := (H.quadrature j).atom (P j) (H.oldPL j) _ (hRp j) i
    rw [self] at h
    exact (weight_of_area old j i).trans h
  have wn j i : new.weight j i = A j i (atom (F.R j)) (atom (Z j)) := by
    have h := (H.quadrature j).atom (Z j) (H.newPL j) _ (hRp j) i
    rw [← H.update j] at h
    exact (weight_of_area new j i).trans (h.trans (facePair_symm _ _ _ _))
  have mix j v i : Q (new.refs j) (F.L j v) (F.L j (Pi.single i 1)) =
      A j i (F.L j v) (atom (Z j)) := by
    rw [Q_symm,H.update]
    exact ((H.quadrature j).atom (Z j) (H.newPL j) _ (H.liftPL j v) i).trans
      (facePair_symm _ _ _ _)
  have ff j v i := faceEstimates (F.u j i) (remainingRefs (old.refs j) H.slot) (F.R j) (H.D j)
    (H.epsilonPos j) (F.L j v) (H.facePos j i) (H.descent j i)
    (twoSidedPL (H.generators j) (F.L j v) (H.liftPL j v)) (H.intrinsicAF j i)
  have pp j i : 0 ≤ supportFn (P j) (F.u j i) := by
    simpa using inner_le_supportFn (P j) (F.u j i) (H.baseZero j)
  have pc j i : supportFn (P j) (F.u j i) ≤ supportFn (Z j) (F.u j i) := by
    obtain ⟨x,hx,hh⟩ := exists_supportPoint (P j) (F.u j i)
    have hle := inner_le_supportFn (H.D j) (F.u j i) (H.nested j hx)
    simp only [Z,supportFn_add,supportFn_pos_smul (H.epsilonPos j).le,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    exact (hh ▸ hle).trans (le_add_of_nonneg_right (mul_nonneg (H.epsilonPos j).le (F.positive j i).le))
  have ch j i := common_domination (F.u j i) (remainingRefs (old.refs j) H.slot) (P j) (F.R j)
    (H.D j) (H.anchorSummand j) (H.innerSummand j) (H.epsilonPos j) (H.epsilonUnit j) H.large
    (H.facePos j i) (H.descent j i)
  refine ⟨P,Z, (fun j i => A j i (atom (Z j)) (atom (Z j))),
    (fun j i => A j i (atom (P j)) (atom (Z j))),
    (fun j v i => A j i (F.L j v) (F.L j v)), H.K,H.L,by linarith [H.large],?_,?_,?_,
    pp,pc,(fun j i => (pc j i).trans (H.size j i)),?_,?_,?_,?_,H.first,H.second,H.back,
    (fun j i => H.facePos j i _ _),?_,?_,?_⟩
  · intro j i
    rw [wn]
    exact (ff j 0 i).1
  · intro j v i h
    rw [mix]
    exact (ff j v i).2.1 h
  · intro j v i h
    rw [wn] at h
    exact (ff j v i).2.2 h
  · intro j i
    exact (sub_le_self _ (pp j i)).trans (H.size j i)
  · intro j v
    have h := H.quadrature j (P j) (F.L j v) (F.L j v) (H.liftPL j v) (H.liftPL j v)
    exact (self j ▸ h).symm
  · intro j v
    rw [H.update]
    exact (H.quadrature j (Z j) _ _ (H.liftPL j v) (H.liftPL j v)).symm
  · intro j x
    rw [H.update]
    exact Q_exchange_adjacent _ _ _ _
  · intro j i
    rw [wn]
    exact (ch j i).1
  · intro j i
    rw [wo]
    exact (ch j i).2.trans_eq
      (congrArg (H.L * ·) (facePair_symm _ _ (atom (F.R j)) (atom (P j))))
  · intro j x
    rw [H.update]
    have h := (H.quadrature j).test (Z j) (H.newPL j) (atom (P j))
      (by simpa using H.oldPL j) x
    simpa only [A,facePair_symm _ _ (atom (Z j)) (atom (P j)),mul_comm (F.ev j x _)] using h

end AFPart2.Geometry.Stages
