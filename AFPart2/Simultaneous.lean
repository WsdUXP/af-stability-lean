import AFPart2.PolyReplacement
import AFPart2.OneBlock
import AFPart2.Symmetry

/-! Concrete assembly of Proposition sim. A kernel is represented by the
annihilator of the mixed-volume bilinear form. The local geometric inputs
below are stated before choosing corrections, for each single changed block. -/

noncomputable section
open Set MeasureTheory
namespace AFPart2.Geometry

variable {k : ℕ}

def subspaceBall {n : ℕ} (E : Submodule ℝ (Space n)) : Body n where
  carrier := Metric.closedBall 0 1 ∩ (E : Set (Space n))
  nonempty' := ⟨0, Metric.mem_closedBall_self (by norm_num), E.zero_mem⟩
  convex' := (convex_closedBall _ _).inter E.convex
  isCompact' := (isCompact_closedBall _ _).inter_right E.closed_of_finiteDimensional

def criticalBall (C : Refs k) (a : MaxBlock C) : Virtual (k+2) :=
  atom (subspaceBall (blockSpace C a.val))

/-- Select only the designated blocks out of a specified replacement. -/
def partialReplacement (C D : Refs k) (I : Finset (MaxBlock C)) : Refs k := by
  classical
  exact fun i => if ∃ a ∈ I, i ∈ a.val then D i else C i

@[simp] theorem partialReplacement_empty (C D : Refs k) : partialReplacement C D ∅ = C := by
  classical
  funext i
  simp [partialReplacement]

@[simp] theorem partialReplacement_self (C : Refs k) (I : Finset (MaxBlock C)) :
    partialReplacement C C I = C := by
  classical
  funext i
  simp [partialReplacement]

@[simp] theorem partialReplacement_all {C D : Refs k} (hD : anyReplacement C D) :
    partialReplacement C D Finset.univ = D := by
  classical
  funext i
  by_cases hi : ∃ a : MaxBlock C, i ∈ a.val
  · simp [partialReplacement, hi]
  · simp [partialReplacement, hi, hD.1 i (by simpa using hi)]

private theorem radical_iff_form_zero (Q : LinearMap.BilinForm ℝ (Virtual (k+2))) (x) :
    AFPart2.inRadical Q x ↔ Q x = 0 := by
  constructor
  · intro h
    exact LinearMap.ext h
  · intro h z
    rw [h]
    rfl

private noncomputable instance (C : Refs k) : DecidableEq (MaxBlock C) := Classical.decEq _

/-- Local facts used before and during the deletion induction. The moment
representer g and scalar c are independent of the chosen replacement D. -/
structure LocalCorrectionFacts (C : Refs k) : Prop where
  representer : ∀ (f : Virtual (k+2)), AFPart2.inRadical (form C) f → ∀ a : MaxBlock C,
    ∃ g ∈ blockVirtual (blockSpace C a.val), ∃ c : ℝ, c ≠ 0 ∧
      ∀ D, anyReplacement C D →
        form (partialReplacement C D {a}) g (atom (ball _)) =
          c * form (partialReplacement C D {a}) f (atom (ball _))
  intrinsicZero : ∀ (a : MaxBlock C) z, z ∈ blockVirtual (blockSpace C a.val) →
    form C z (atom (ball _)) = 0 → Degenerate C a (eval z)
  blockProjection : ∀ D, anyReplacement C D → ∀ (a : MaxBlock C) z,
    z ∈ blockVirtual (blockSpace C a.val) →
      ∃ t : ℝ, form (partialReplacement C D {a}) z =
        t • form (partialReplacement C D {a}) (criticalBall C a)
  offBlock : ∀ D, anyReplacement C D → ∀ I (a : MaxBlock C) z,
    a ∉ I → Degenerate C a (eval z) → AFPart2.inRadical (form (partialReplacement C D I)) z
  selfZero : ∀ D, anyReplacement C D → ∀ I (a : MaxBlock C), a ∈ I →
    form (partialReplacement C D I) (criticalBall C a) (criticalBall C a) = 0
  crossPos : ∀ D, anyReplacement C D → ∀ I (a b : MaxBlock C), a ∈ I → b ∈ I → a ≠ b →
    0 < form (partialReplacement C D I) (criticalBall C b) (criticalBall C a)
  ballPos : ∀ D, anyReplacement C D → ∀ a : MaxBlock C,
    0 < form (partialReplacement C D {a}) (criticalBall C a) (atom (ball _))

/-- Equation (52) for a single replacement applied to any partially changed
collection. This local input contains no correction or simultaneous statement. -/
def OneBlockLine (C : Refs k) : Prop :=
  ∀ D, anyReplacement C D → ∀ (I : Finset (MaxBlock C)) (a : MaxBlock C) x, a ∈ I →
    AFPart2.inRadical (form (partialReplacement C D (I.erase a))) x →
    ∃ t : ℝ, form (partialReplacement C D I) x =
      t • form (partialReplacement C D I) (criticalBall C a)

/-- Proposition sim from the block projection, the blockwise measure
representation, positivity, and the local one-dimensional obstruction. -/
theorem simultaneousCorrection_of_localFacts {C : Refs k}
    (H : LocalCorrectionFacts C) (line : OneBlockLine C) : SimultaneousCorrection C := by
  classical
  intro f hf
  let P := {D : Refs k // anyReplacement C D}
  let area (D : P) (I : Finset (MaxBlock C)) := form (partialReplacement C D.val I)
  let B : Virtual (k+2) := atom (ball _)
  let δ := fun (a : MaxBlock C) (z : Virtual (k+2)) => Degenerate C a (eval z)
  have hC : anyReplacement C C := ⟨fun _ _ => rfl, fun _ => Or.inr (fun _ _ => rfl)⟩
  have corr (a : MaxBlock C) : ∃ χ, δ a χ ∧ ∀ D : P,
      (∃ t : ℝ, area D {a} χ = t • area D {a} (criticalBall C a)) ∧
      area D {a} χ B = area D {a} f B := by
    obtain ⟨g, hg, c, hc, hrep⟩ := H.representer f hf a
    let χ := c⁻¹ • g
    have hχmem := (blockVirtual (blockSpace C a.val)).smul_mem c⁻¹ hg
    have cal (D : Refs k) (hD : anyReplacement C D) :
        form (partialReplacement C D {a}) χ B = form (partialReplacement C D {a}) f B := by
      change form (partialReplacement C D {a}) (c⁻¹ • g) (atom (ball _)) = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hrep D hD, inv_mul_cancel_left₀ hc]
    refine ⟨χ, H.intrinsicZero a χ hχmem ?_, ?_⟩
    · simpa [B, hf B] using (cal C hC).trans (by simpa using hf B)
    · intro D
      exact ⟨H.blockProjection D.val D.property a χ hχmem, cal D.val D.property⟩
  obtain ⟨χ, hdeg, hall⟩ := AFPart2.Replacement.simultaneousCorrection
    area (criticalBall C) (fun a => LinearMap.applyₗ (criticalBall C a))
    (LinearMap.applyₗ B) f δ
    (fun D => by simpa [area, ← radical_iff_form_zero] using hf)
    (fun D I a z ha hz => (radical_iff_form_zero _ _).mp (H.offBlock _ D.property I a z ha hz))
    corr
    (fun D I a x ha h => line _ D.property I a x ha ((radical_iff_form_zero _ _).mpr h))
    (fun D I a ha => H.selfZero _ D.property I a ha)
    (fun D I a b ha hb hab => H.crossPos _ D.property I a b ha hb hab)
    (fun D a => H.ballPos _ D.property a)
  refine ⟨χ, hdeg, ?_⟩
  intro D hD
  apply (radical_iff_form_zero _ _).mpr
  simpa [area, blockSum, partialReplacement_all hD] using hall ⟨D,hD⟩ Finset.univ


/-- Coordinates on an orthonormal identification of a critical direction
space with Euclidean space. Only the first moments and the represented square
are needed by the one-block argument. -/
abbrev blockDim (C : Refs k) (a : MaxBlock C) := Module.finrank ℝ (blockSpace C a.val)

private def normalMap (d : ℕ) : C(Dir d, Space d) := ⟨Subtype.val, continuous_subtype_val⟩

/-- One-block geometric data in the integral formulas. The two measures are
given in the same orthonormal coordinates of the block. The atomic test uses
unrestricted replacement collections. -/
structure BlockSquareData (C D : Refs k) (I : Finset (MaxBlock C))
    (a : MaxBlock C) (x : Virtual (k+2)) where
  g : C(Dir (blockDim C a), ℝ)
  oldArea : Area (blockDim C a)
  newArea : Area (blockDim C a)
  centeredOld : ∀ L : Space (blockDim C a) →ₗ[ℝ] ℝ,
    (∫ u : Dir (blockDim C a), L (u : Space (blockDim C a)) ∂(oldArea : Measure (Dir (blockDim C a)))) = 0
  centeredNew : ∀ L : Space (blockDim C a) →ₗ[ℝ] ℝ,
    (∫ u : Dir (blockDim C a), L (u : Space (blockDim C a)) ∂(newArea : Measure (Dir (blockDim C a)))) = 0
  oldSquare : (∫ u, g u ∂(oldArea : Measure (Dir (blockDim C a)))) = 0
  newSquare : form (partialReplacement C D I) x x =
    ∫ u, g u ∂(newArea : Measure (Dir (blockDim C a)))
  admissible : supp newArea ⊆ supp oldArea
  primitive : AFPart2.primitiveNonpos (form (partialReplacement C D I)) (atom (ball _))
  ballSquare : 0 < form (partialReplacement C D I) (atom (ball _)) (atom (ball _))
  ballMixed : 0 < form (partialReplacement C D I) (criticalBall C a) (atom (ball _))
  originalCross : form (partialReplacement C D I) x (criticalBall C a) = 0
  atomic : ∀ w ∈ AFPart2.Replacement.nonnegativeWeights (Dir (blockDim C a)),
    Finsupp.linearCombination ℝ (fun u : Dir (blockDim C a) => (u : Space (blockDim C a))) w = 0 →
    ∃ T : Refs k, AFPart2.primitiveNonpos (form T) (atom (ball _)) ∧
      0 < form T (criticalBall C a) (atom (ball _)) ∧ form T x (criticalBall C a) = 0 ∧
      form T (criticalBall C a) (criticalBall C a) = 0 ∧
      form T x x = Finsupp.linearCombination ℝ g w

/-- The concrete local implication derives (52) by integrating and applying
primitive AF, followed by the two-block deletion argument. -/
theorem simultaneousCorrection_of_blockGeometry {C : Refs k} (H : LocalCorrectionFacts C)
    (square : ∀ D, anyReplacement C D → ∀ (I : Finset (MaxBlock C)) (a : MaxBlock C) x, a ∈ I →
      AFPart2.inRadical (form (partialReplacement C D (I.erase a))) x →
      Nonempty (BlockSquareData C D I a x)) : SimultaneousCorrection C := by
  apply simultaneousCorrection_of_localFacts H
  intro D hD I a x ha hx
  obtain ⟨Z⟩ := square D hD I a x ha hx
  apply AFPart2.Replacement.oneBlockLine (form (partialReplacement C D I)) x
    (criticalBall C a) (atom (ball _)) (form_symm _) Z.primitive Z.ballSquare Z.ballMixed
    Z.originalCross (H.selfZero D hD I a ha) (normalMap (blockDim C a)) Z.g
    (Z.oldArea : Measure (Dir (blockDim C a))) (Z.newArea : Measure (Dir (blockDim C a)))
    AFPart2.Replacement.positiveMoment_onto _ Z.centeredOld Z.centeredNew
    Z.oldSquare Z.admissible Z.newSquare
  intro w hw hz
  obtain ⟨T,hT⟩ := Z.atomic w hw hz
  exact ⟨form T,form_symm T,hT⟩

end AFPart2.Geometry
