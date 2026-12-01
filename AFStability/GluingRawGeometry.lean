import AFStability.GluingCase
import AFStability.GluingFinish

/-! Discharge the individual-component estimate in Lemma 2.2 by applying
the proved intrinsic duality theorem to genuine block virtual bodies. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
namespace AFStability.Gluing
variable {k : ℕ}

private theorem singleton_pair_zero (D : Refs k) (s : Space (k+2)) (X : Body (k+2)) :
    form D (atom (pointBody s)) (atom X) = 0 := by
  have h := area_centered_point D X _ (PartI.area_spec D X) s
  rw [← supportFn_pointBody,PartI.area_spec D X] at h
  simpa using (mul_eq_zero.mp h).resolve_left (by positivity)

/-- Part I input for a trace comparison. For a variation in i, the scalar
projection formula for every *other* unchanged block j annihilates its
zero-intrinsic-moment functions. -/
structure ComparisonCharts (C : Refs k) (a b : MaxBlock C)
    (ξ : Unchanged a b → Area (k+2)) (D : Refs k) (X : Body (k+2)) where
  probe : ∀ i : Unchanged a b, Probe D (blockSpace C i.val.val) X
  others : ∀ (i j : Unchanged a b), j ≠ i → ∀ A, direction A = ⊤ → ∃ t : ℝ,
    ∀ z ∈ blockVirtual (blockSpace C j.val.val),
      form (intrinsicReplacement D (probe i).index (probe i).chart A) z (atom X) =
        t * blockIntegral (ξ j) z

theorem ComparisonCharts.duality {C D : Refs k} {a b : MaxBlock C}
    {ξ : Unchanged a b → Area (k+2)} {X : Body (k+2)} (G : ComparisonCharts C a b ξ D X)
    (w : Fn (k+2)) (s : Space (k+2)) (χ : Unchanged a b → Fn (k+2))
    (eqw : w = lin _ s + ∑ j, χ j) (hχ : ∀ j, χ j ∈ component C j.val (ξ j)) (i : Unchanged a b) :
    ∃ t ∈ blockSpace C i.val.val, absIntegral (PartI.area D X) (χ i - lin _ t) ≤ absIntegral (PartI.area D X) w := by
  classical
  choose z hz ht using hχ
  let v := atom (pointBody s) + ∑ j, z j
  have he : virtualTrace _ v = w := by
    have hs : virtualTrace _ (atom (pointBody s)) = lin _ s := by
      ext u
      change eval (atom (pointBody s)) u = linearFn s u
      simp
    rw [eqw]
    simp [v,hs,ht]
  have htest : (G.probe i).vanish (v-z i) := by
    intro A hA
    let T := intrinsicReplacement D (G.probe i).index (G.probe i).chart A
    have signed (j : Unchanged a b) (hj : j ≠ i) : form T (z j) (atom X) = 0 := by
      obtain ⟨t,htt⟩ := G.others i j hj A hA
      rw [htt _ (hz j).1, show blockIntegral (ξ j) (z j) = 0 from (hz j).2,mul_zero]
    have sum : (∑ j, form T (z j) (atom X)) = form T (z i) (atom X) :=
      Finset.sum_eq_single i (fun j _ hj => signed j hj) (by simp)
    change form T (v-z i) (atom X) = 0
    simpa [v,LinearMap.sum_apply,sum] using singleton_pair_zero T s X
  obtain ⟨t,heT,hh⟩ := (G.probe i).compare (z := v) (hz i).1 htest
  exact ⟨t,heT,by simpa only [he,ht] using hh⟩

/-- Build the comparison geometry entirely from projection coefficients,
centering, support span, and the varying-block charts. -/
def comparisonFromCharts {C : Refs k} (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2))
    (E : Submodule ℝ (Space (k+2))) (D D' : Refs k) (X Y : Body (k+2))
    (span : Submodule.span ℝ (Subtype.val '' supp (PartI.area D' Y)) = Eᗮ)
    (centered : ∀ i (v : Space (k+2)), (∫ x, linearFn v x ∂(ξ i : Measure (Dir (k+2)))) = 0)
    (factors : ∀ i : Unchanged a b, ∃ t ≥ (0 : ℝ), ∀ z ∈ blockVirtual (blockSpace C i.val.val),
      form D z (atom X) = t * form D' z (atom Y))
    (charts : ComparisonCharts C a b ξ D' Y) : ComparisonGeometry C a b ξ E D D' X Y :=
  ⟨span,centered,factors,fun w _ s χ eqw hχ i => charts.duality w s χ eqw hχ i⟩

end AFStability.Gluing
