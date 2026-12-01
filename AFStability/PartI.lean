import AFPart2.ApproximateOriginal
import AFPart2.ClassicalReduction
import AFPart2.UniformVolumes
import AFPart2.AreaUniqueness

/-! Geometric facts cited from Part I of the equality paper. Their hypotheses
and conclusions refer to convex bodies and polarized Euclidean volume. -/
noncomputable section
namespace AFStability.PartI
open AFPart2 AFPart2.Geometry
variable {k : ℕ}

-- Equality §2.1, equation (2.2).
axiom exists_area (C : Refs k) (X : Body (k+2)) : ∃ μ, IsArea C X μ

noncomputable def area (C : Refs k) (X : Body (k+2)) : Area (k+2) :=
  (exists_area C X).choose

theorem area_spec (C : Refs k) (X : Body (k+2)) : IsArea C X (area C X) :=
  (exists_area C X).choose_spec

-- Equality Fact 2.1. DimensionTest lists the subsets according to whether
-- they contain neither, one, or both of the two test slots.
axiom dimension_criterion (k : ℕ) : MixedVolumeDimensionCriterion k

theorem nonnegative (C : Refs k) (X T : Body (k+2)) : 0 ≤ mv C X T :=
  (dimension_criterion k C X T).1

-- Equality §2.1, basic properties following (2.1).
axiom monotone (C : Refs k) {X Y : Body (k+2)} (h : X.carrier ⊆ Y.carrier)
    (T : Body (k+2)) : mv C X T ≤ mv C Y T

-- Ordinary Alexandrov–Fenchel, invoked in §5.2 in both relevant dimensions.
axiom body_AF (C : Refs k) (X Y : Body (k+2)) :
  mv C X X * mv C Y Y ≤ (mv C X Y)^2

-- Equality §2.1, locality argument immediately preceding (2.3).
axiom locality (C : Refs k) : DisjointLocality C

-- Equality §2, equation (2.4).
axiom maximal_support (C : Refs k) (X : Body (k+2)) :
  supp (area C X) ⊆ supp (area C (ball _))

-- Equality §3.1, consequence of Fact 2.1.
theorem full_positive (C : Refs k) (hc : Critical C) (T : Body (k+2))
    (hT : direction T = ⊤) : 0 < mv C T T := by
  apply (dimension_criterion k C T T).2.mpr
  simpa only [hT] using dimensionTest_full_self hc

theorem ball_positive (C : Refs k) (hc : Critical C) : 0 < mv C (ball _) (ball _) :=
  full_positive C hc _ (direction_ball _)

theorem add (C : Refs k) (X Y Z : Body (k+2)) :
    mv C (X+Y) Z = mv C X Z + mv C Y Z :=
  mv_add_of_area (area_spec C Z) X Y

theorem smul (C : Refs k) (t : ℝ) (ht : 0 < t) (X Z : Body (k+2)) :
    mv C (t • X) Z = t * mv C X Z := mv_smul_of_area (area_spec C Z) ht.le X

theorem primitive (C : Refs k) {T : Body (k+2)} (ht : 0 < mv C T T) :
    Stability.PrimitiveAF (form C) (atom T) :=
  primitive_of_body_AF C T (add C) (smul C) (body_AF C) ht

theorem zero_eval (C : Refs k) (f : Virtual (k+2)) (hf : eval f = 0) :
    inRadical (form C) f := zeroEval_radical_of_areas C (exists_area C) f hf

end AFStability.PartI
