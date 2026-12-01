import AFPart2.FaceTransition

/-! A classical mixed area measure on a common polytopal fan has atoms given
by mixed volumes in the exposed hyperplanes. Its ordinary body-level identity
suffices for every virtual PL test in the adjacent-stage construction. -/
noncomputable section
open MeasureTheory
namespace AFPart2.Geometry.Stages
open Geometry
variable {k : ℕ}

/-- Positive atomic facet measure for a collection with two distinguished
polytopes. Facet integrals sum over the finitely many actual normal vectors. -/
def atomicFaceMeasure (F : Fan k) (j : ℕ) (D : Refs k) (b : Fin k)
    (K L : Body (k+2)) : Measure (Dir (k+2)) :=
  ∑ i, ENNReal.ofReal (facePair (F.u j i) (remainingRefs D b) (atom K) (atom L)) •
    Measure.dirac (F.u j i)

/-- The classical integrated face-area formula, tested only on honest convex
bodies. K, L are polytopes with support functions PL on the chosen fan. -/
def ConvexFacetLaw (F : Fan k) (j : ℕ) (D : Refs k) (b : Fin k) : Prop :=
  ∀ (X K L : Body (k+2)), isPoly K → isPoly L → PL (F.R j) (supportFn K) →
    PL (F.R j) (supportFn L) → Q (Function.update D b X) (atom K) (atom L) =
      ∫ u, supportFn X u ∂atomicFaceMeasure F j D b K L

theorem integral_atomicFaceMeasure (F : Fan k) (j : ℕ) (D : Refs k) (b : Fin k) (X K L : Body (k+2))
    (hn : ∀ i, 0 ≤ facePair (F.u j i) (remainingRefs D b) (atom K) (atom L)) :
    (∫ u, supportFn X u ∂atomicFaceMeasure F j D b K L) =
      ∑ i, supportFn X (F.u j i) * facePair (F.u j i) (remainingRefs D b) (atom K) (atom L) := by
  unfold atomicFaceMeasure
  rw [integral_finset_sum_measure]
  · simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hn _),smul_eq_mul,
      mul_comm (supportFn X _)]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem scalar_on_PL {R : Body (k+2)} (hR : isPoly R) (G : NormalConeGenerators R)
    (B C : V k →ₗ[ℝ] ℝ)
    (db : ∀ x y, eval x = eval y → B x = B y)
    (dc : ∀ x y, eval x = eval y → C x = C y)
    (raw : ∀ K : Body (k+2), isPoly K → PL R (supportFn K) → B (atom K) = C (atom K))
    (v : V k) (hv : PL R (eval v)) : B v = C v := by
  obtain ⟨K,a,hK,_,he⟩ := liftPL_on_generated_fan G (eval v) hv
  have hR' := supportFn_PL_of_refines (refines_refl R)
  have heq : eval v = eval (atom K-a • atom R) := by
    ext u
    simpa only [map_sub,map_smul,eval_atom,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using he u
  have hk : supportFn K = eval v + a • supportFn R := by
    ext u
    change supportFn K u = eval v u + a * supportFn R u
    linarith [he u]
  rw [db _ _ heq,dc _ _ heq]
  simp only [map_sub,map_smul,raw K hK (hk ▸ pl_add hv (pl_smul _ hR')),raw R hR hR']

/-- Polarization on PL representatives derives all of FaceQuadrature from a
single positive mixed-area formula on actual polytopes. -/
theorem faceQuadrature_of_convexFacetLaw {F : Fan k} (j : ℕ) (D : Refs k) (b : Fin k)
    (hR : isPoly (F.R j)) (G : NormalConeGenerators (F.R j)) (law : ConvexFacetLaw F j D b)
    (pos : ∀ i (X Y : Body (k+2)), 0 ≤ facePair (F.u j i) (remainingRefs D b) (atom X) (atom Y))
    (ambient : ∀ X v w, eval v = eval w → ∀ z,
      Q (Function.update D b X) v z = Q (Function.update D b X) w z)
    (localDesc : ∀ i v w, eval v = eval w → ∀ z,
      facePair (F.u j i) (remainingRefs D b) v z = facePair (F.u j i) (remainingRefs D b) w z) :
    FaceQuadrature F j D b := by
  intro X v z hv hz
  let B := Q (Function.update D b X)
  let C : Diagonal.Form (V k) := ∑ i, supportFn X (F.u j i) • facePair (F.u j i) (remainingRefs D b)
  have val (x y : V k) : C x y = ∑ i, supportFn X (F.u j i) * facePair (F.u j i) (remainingRefs D b) x y := by
    simp [C,LinearMap.sum_apply]
  have cs (x y : V k) : C x y = C y x := by simp only [val,facePair_symm _ _ x y]
  have db (x y : V k) (h : eval x = eval y) (q : V k) : B x q = B y q := ambient X _ _ h q
  have dc (x y : V k) (h : eval x = eval y) (q : V k) : C x q = C y q := by simp only [val,localDesc _ _ _ h q]
  have cb (x y : V k) (h : eval x = eval y) (q : V k) : B q x = B q y :=
    (Q_symm _ _ _).trans ((db x y h q).trans (Q_symm _ _ _))
  have cc (x y : V k) (h : eval x = eval y) (q : V k) : C q x = C q y :=
    (cs q x).trans ((dc x y h q).trans (cs y q))
  have atoms (K L : Body (k+2)) (hK : isPoly K) (hL : isPoly L)
      (hk : PL (F.R j) (supportFn K)) (hl : PL (F.R j) (supportFn L)) :
      B (atom K) (atom L) = C (atom K) (atom L) := by
    rw [val]
    exact (law X K L hK hL hk hl).trans (integral_atomicFaceMeasure F j D b X K L fun i => pos i K L)
  have first (L : Body (k+2)) (hL : isPoly L) (hl : PL (F.R j) (supportFn L)) :
      B v (atom L) = C v (atom L) := by
    apply scalar_on_PL hR G (B.flip (atom L)) (C.flip (atom L)) (fun x y h => db x y h _)
      (fun x y h => dc x y h _) _ v hv
    exact fun K hK hk => atoms K L hK hL hk hl
  exact (scalar_on_PL hR G (B v) (C v) (fun x y h => cb x y h _) (fun x y h => cc x y h _)
    first z hz).trans (val v z)

end AFPart2.Geometry.Stages
