import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Convex.Body
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.NormNum

/-! Geometric vocabulary for Part II. The parameter k is the number of reference
bodies, so the ambient dimension is always k+2 (including the planar case).
Mixed volumes are defined by finite differences of actual Euclidean volume.
Formal linear combinations let us evaluate virtual bodies without choosing
representatives in a quotient. -/
noncomputable section
open Set Finset MeasureTheory Filter
open scoped Pointwise BigOperators
namespace AFPart2.Geometry

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Dir (n : ℕ) := ↥(Metric.sphere (0 : Space n) 1)

abbrev Body (n : ℕ) := ConvexBody (Space n)

def ball (n : ℕ) : Body n where
  carrier := Metric.closedBall 0 1
  nonempty' := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  isCompact' := isCompact_closedBall _ _
  convex' := convex_closedBall _ _

def supportFn {n : ℕ} (K : Body n) (u : Dir n) : ℝ :=
  sSup ((fun x => inner ℝ x (u : Space n)) '' K.carrier)

def isPoly {n : ℕ} (K : Body n) : Prop :=
  ∃ s : Finset (Space n), K.carrier = convexHull ℝ (s : Set (Space n))

def direction {n : ℕ} (K : Body n) : Submodule ℝ (Space n) :=
  Submodule.span ℝ (K.carrier - K.carrier)

/-- Finite-difference polarization, with the normalization V(K[n]) = volume(K).
The list has length dim E in each use below. -/
def polarization {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (vol : Measure E) (A : List (Set E)) : ℝ := by
  classical
  exact (∑ s ∈ (Finset.univ : Finset (Fin A.length)).powerset,
    (-1 : ℝ) ^ (A.length - s.card) * (vol (∑ i ∈ s, A.get i)).toReal) /
    (Nat.factorial A.length : ℝ)

abbrev Refs (k : ℕ) := Fin k → Body (k+2)

def mv {k : ℕ} (C : Refs k) (K L : Body (k+2)) : ℝ :=
  polarization volume (K.carrier :: L.carrier :: List.ofFn (fun i => (C i).carrier))

abbrev Virtual (n : ℕ) := Body n →₀ ℝ

def atom {n : ℕ} (K : Body n) : Virtual n := Finsupp.single K 1

def eval {n : ℕ} : Virtual n →ₗ[ℝ] (Dir n → ℝ) :=
  Finsupp.linearCombination ℝ supportFn

@[simp] theorem eval_atom {n : ℕ} (K : Body n) : eval (atom K) = supportFn K := by
  classical
  simp [eval, atom]

def form {k : ℕ} (C : Refs k) : LinearMap.BilinForm ℝ (Virtual (k+2)) :=
  Finsupp.linearCombination ℝ (fun K => Finsupp.linearCombination ℝ (mv C K))

@[simp] theorem form_atom {k : ℕ} (C : Refs k) (K L : Body (k+2)) :
    form C (atom K) (atom L) = mv C K L := by
  classical
  simp [form, atom]

def blockSpace {k : ℕ} (C : Refs k) (a : Finset (Fin k)) : Submodule ℝ (Space (k+2)) :=
  ⨆ i ∈ a, direction (C i)

def Critical {k : ℕ} (C : Refs k) : Prop :=
  ∀ a : Finset (Fin k), a.Nonempty → a.card + 1 ≤ Module.finrank ℝ (blockSpace C a)

def IsCriticalSet {k : ℕ} (C : Refs k) (a : Finset (Fin k)) : Prop :=
  a.Nonempty ∧ Module.finrank ℝ (blockSpace C a) = a.card + 1

def MaxBlock {k : ℕ} (C : Refs k) := {a : Finset (Fin k) //
  IsCriticalSet C a ∧ ∀ b, IsCriticalSet C b → a ⊆ b → a = b}

instance {k : ℕ} (C : Refs k) : Fintype (MaxBlock C) := by
  classical
  unfold MaxBlock
  infer_instance

/-- A reference slot may be an off-origin translate of a subset of E.
Use it in place when contained in E, and otherwise move a point to zero.
This is the translation convention for intrinsic volumes. -/
def referenceIn {n : ℕ} (E : Submodule ℝ (Space n)) (K : Body n) : Set E := by
  classical
  exact if K.carrier ⊆ (E : Set (Space n)) then Subtype.val ⁻¹' K.carrier
    else Subtype.val ⁻¹' ((fun x : Space n => x - K.nonempty'.choose) '' K.carrier)

theorem referenceIn_of_subset {n : ℕ} (E : Submodule ℝ (Space n)) {K : Body n}
    (h : K.carrier ⊆ (E : Set (Space n))) : referenceIn E K = Subtype.val ⁻¹' K.carrier := by
  simp [referenceIn,h]

def intrinsicFor {k : ℕ} (C : Refs k) (indices : Finset (Fin k))
    (E : Submodule ℝ (Space (k+2))) (K : Body (k+2)) : ℝ := by
  classical
  let A := (indices.sort (· ≤ ·)).map (fun i => referenceIn E (C i))
  exact polarization volume ((Subtype.val ⁻¹' K.carrier : Set E) :: A)

theorem intrinsicFor_congr {k : ℕ} {C D : Refs k} {s : Finset (Fin k)}
    (h : ∀ i ∈ s, C i = D i) (E : Submodule ℝ (Space (k+2))) (K : Body (k+2)) :
    intrinsicFor C s E K = intrinsicFor D s E K := by
  unfold intrinsicFor
  apply congrArg (fun A : List (Set E) => polarization volume ((Subtype.val ⁻¹' K.carrier) :: A))
  apply List.map_congr_left
  intro i hi
  rw [h i (by simpa using hi)]

def intrinsic {k : ℕ} (C : Refs k) (a : MaxBlock C) :=
  intrinsicFor C a.val (blockSpace C a.val)

def centeredRefs {k : ℕ} (C : Refs k) : Prop := ∀ i, (0 : Space (k+2)) ∈ (C i).carrier

def Degenerate {k : ℕ} (C : Refs k) (a : MaxBlock C) (f : Dir (k+2) → ℝ) : Prop :=
  ∃ M N : Body (k+2), M.carrier ⊆ (blockSpace C a.val : Set (Space (k+2))) ∧
    N.carrier ⊆ (blockSpace C a.val : Set (Space (k+2))) ∧ intrinsic C a M = intrinsic C a N ∧
    f = supportFn M - supportFn N

def linearFn {n : ℕ} (s : Space n) (u : Dir n) : ℝ := inner ℝ s (u : Space n)

abbrev Area (n : ℕ) := FiniteMeasure (Dir n)

/-- Topological support of the finite Borel measure on the sphere. -/
def supp {n : ℕ} (μ : Area n) : Set (Dir n) := (μ : Measure (Dir n)).support

/-- Characterizing identity for the genuine mixed area measure S_(X,C). -/
def IsArea {k : ℕ} (C : Refs k) (X : Body (k+2)) (μ : Area (k+2)) : Prop :=
  ∀ K : Body (k+2), (∫ u, supportFn K u ∂(μ : Measure (Dir (k+2)))) =
    (k+2 : ℕ) * mv C K X

def represented {k : ℕ} (C : Refs k) (μ : Area (k+2)) (f : Dir (k+2) → ℝ) : Prop :=
  ∃ (s : Space (k+2)) (χ : MaxBlock C → Dir (k+2) → ℝ),
    (∀ a, Degenerate C a (χ a)) ∧ ∀ u ∈ supp μ, f u = linearFn s u + ∑ a, χ a u

def difference {n : ℕ} (K L : Body n) (a : ℝ) : Virtual n := atom K - a • atom L

@[simp] theorem eval_difference {n : ℕ} (K L : Body n) (a : ℝ) (u : Dir n) :
    eval (difference K L a) u = supportFn K u - a * supportFn L u := by
  simp [difference]

/-- Exact geometric target. The two clauses record the iff and uniqueness of
the scale for every witness. The mixed area measure is quantified through its
standard defining identity; this avoids assuming a default choice of measure. -/
def TheoremB : Prop :=
  ∀ (k : ℕ) (C : Refs k), centeredRefs C → Critical C →
  ∀ (μ : Area (k+2)), IsArea C (ball _) μ →
  ∀ (K L : Body (k+2)), 0 < mv C K L →
    (mv C K L ^ 2 = mv C K K * mv C L L ↔
      ∃ a : ℝ, 0 < a ∧ represented C μ (eval (difference K L a))) ∧
    (∀ a : ℝ, 0 < a → represented C μ (eval (difference K L a)) →
      a = mv C K L / mv C L L)

end AFPart2.Geometry
