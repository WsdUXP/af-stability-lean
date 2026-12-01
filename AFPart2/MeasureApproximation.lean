import AFPart2.Manuscript
import AFPart2.LimitLinearity
import AFPart2.Quadrature
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Section 6, approximation of all intrinsic block measures. The inputs from
convex geometry are explicitly separated from the spanning, gluing and limiting
arguments. The ambient sphere convention is that of `IsIntrinsicArea`. -/
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace AFPart2.Geometry
open AFPart2.Replacement
variable {k n : ℕ}

/-- Linear span of the (embedded) support, including lower-dimensional measures. -/
def supportSpan (μ : Area n) : Submodule ℝ (Space n) :=
  Submodule.span ℝ (Subtype.val '' supp μ)

/-- Weak convergence with measures supported inside the original support
implies eventual equality of their linear spans in fixed finite dimension. -/
theorem eventually_supportSpan_eq {μ : Area n} {ν : ℕ → Area n}
    (hlim : Tendsto ν atTop (𝓝 μ)) (hsub : ∀ j, supp (ν j) ⊆ supp μ) :
    ∀ᶠ j in atTop, supportSpan (ν j) = supportSpan μ := by
  let E := supportSpan μ
  let L := (sphereLinear n).comp E.subtype
  let W := L.range
  have detect (v : Space n) (hv : v ∈ E)
      (h0 : ∀ u ∈ supp μ, linearFn v u = 0) : v = 0 := by
    have hker : E ≤ (innerSL ℝ v).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      exact h0 u hu
    exact inner_self_eq_zero.mp (hker hv)
  have faithful (w : W) (hw : ∀ x ∈ (μ : Measure (Dir n)).support, (w : C(Dir n,ℝ)) x = 0) :
      w = 0 := by
    obtain ⟨v,hv⟩ := w.property
    have z := detect v v.property (fun u hu ↦ by
      change (L v) u = 0
      rw [hv]
      exact hw u hu)
    apply Subtype.ext
    rw [← hv, show v = 0 by exact Subtype.ext z, map_zero]
    rfl
  obtain ⟨c,hc,he⟩ := AFPart2.uniform_absIntegral_lower W μ faithful
  filter_upwards [hlim.eventually he] with j hj
  let T := supportSpan (ν j)
  have hTE : T ≤ E := Submodule.span_mono (Set.image_mono (hsub j))
  have hbot : Tᗮ ⊓ E = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    let w := L.rangeRestrict (⟨v,hv.2⟩ : E)
    have hz : AFPart2.absIntegral (ν j) w.val = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [(ν j : Measure (Dir n)).support_mem_ae] with u hu
      change |inner ℝ v (u : Space n)| = 0
      apply abs_eq_zero.mpr
      exact (T.mem_orthogonal' v).mp hv.1 u (Submodule.subset_span ⟨u,hu,rfl⟩)
    have hw := hj w
    rw [hz] at hw
    have hn : ‖w‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hw hc) (norm_nonneg _)
    have hwe : w = 0 := norm_eq_zero.mp hn
    apply detect v hv.2
    intro u _
    exact congrArg (fun b : W ↦ (b : C(Dir n,ℝ)) u) hwe
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal hTE
  rw [hbot] at hdim
  apply Submodule.eq_of_le_of_finrank_le hTE
  simpa using hdim.ge

/-- Two maximal critical blocks containing the same index coincide. -/
theorem maxBlock_eq_of_common_index {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    {i : Fin k} (hia : i ∈ a.val) (hib : i ∈ b.val) : a = b := by
  let X := blockSpace C a.val
  let Y := blockSpace C b.val
  have mono {s t : Finset (Fin k)} (h : s ⊆ t) : blockSpace C s ≤ blockSpace C t := by
    apply iSup₂_le
    intro i hi
    exact le_iSup₂_of_le i (h hi) le_rfl
  have hU : blockSpace C (a.val ∪ b.val) ≤ X ⊔ Y := by
    apply iSup₂_le
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (le_iSup₂_of_le i h le_rfl : direction (C i) ≤ X).trans le_sup_left
    · exact (le_iSup₂_of_le i h le_rfl : direction (C i) ≤ Y).trans le_sup_right
  have hI : blockSpace C (a.val ∩ b.val) ≤ X ⊓ Y :=
    le_inf (mono Finset.inter_subset_left) (mono Finset.inter_subset_right)
  have hi := hc (a.val ∩ b.val) ⟨i, Finset.mem_inter.mpr ⟨hia,hib⟩⟩
  have hne : (a.val ∪ b.val).Nonempty := ⟨i, Finset.mem_union_left _ hia⟩
  have hu := hc (a.val ∪ b.val) hne
  have hsub := add_le_add (Submodule.finrank_mono hU) (Submodule.finrank_mono hI)
  rw [Submodule.finrank_sup_add_finrank_inf_eq] at hsub
  change _ ≤ Module.finrank ℝ (blockSpace C a.val) + Module.finrank ℝ (blockSpace C b.val) at hsub
  rw [a.property.1.2, b.property.1.2] at hsub
  have hcard := Finset.card_union_add_card_inter a.val b.val
  have hu' : IsCriticalSet C (a.val ∪ b.val) := ⟨hne, by omega⟩
  exact Subtype.ext ((a.property.2 _ hu' Finset.subset_union_left).trans
    (b.property.2 _ hu' Finset.subset_union_right).symm)

/-- Simultaneously replace every maximal critical block, with one common body
per block. Disjointness of the maximal blocks makes the choice immaterial. -/
def replaceAll (C : Refs k) (A : MaxBlock C → Body (k+2)) : Refs k := by
  classical
  exact fun i ↦ if h : ∃ a : MaxBlock C, i ∈ a.val then A h.choose else C i

theorem replaceAll_outside (C : Refs k) (A : MaxBlock C → Body (k+2)) :
    outsideFixed C (replaceAll C A) := by
  classical
  intro i hi
  simp [replaceAll, not_exists.mpr (hi ·)]

theorem replaceAll_on {C : Refs k} (hc : Critical C) (A : MaxBlock C → Body (k+2))
    (a : MaxBlock C) {i : Fin k} (hi : i ∈ a.val) : replaceAll C A i = A a := by
  classical
  have hex : ∃ b : MaxBlock C, i ∈ b.val := ⟨a,hi⟩
  simp [replaceAll, hex, maxBlock_eq_of_common_index hc hex.choose a hex.choose_spec hi]

theorem intrinsicArea_congr_on {D D' : Refs k} {s : Finset (Fin k)}
    {E : Submodule ℝ (Space (k+2))} {μ : Area (k+2)}
    (h : ∀ i ∈ s, D i = D' i) (hμ : IsIntrinsicArea D s E μ) :
    IsIntrinsicArea D' s E μ := by
  refine ⟨hμ.1, ?_⟩
  intro K hK
  rw [hμ.2 K hK]
  rw [intrinsicFor_congr h E K]

/-- Intrinsic surface area data eligible for Minkowski's theorem in a block. -/
def minkowskiData (E : Submodule ℝ (Space n)) (ξ : Area n) : Prop :=
  supportSpan ξ = E ∧ (∫ u : Dir n, (u : Space n) ∂(ξ : Measure (Dir n))) = 0

/-- A choice of normalized Minkowski solutions in the block spaces. For
example one may fix the translation of every solution by its Steiner point.
The finite support clause is the polytope case of Minkowski's theorem.
Continuity is only required along centered spanning data. -/
structure BlockMinkowski (C : Refs k) where
  body : MaxBlock C → Area (k+2) → Body (k+2)
  contained : ∀ a ξ, minkowskiData (blockSpace C a.val) ξ →
    (body a ξ).carrier ⊆ (blockSpace C a.val : Set _)
  full : ∀ a ξ, minkowskiData (blockSpace C a.val) ξ →
    direction (body a ξ) = blockSpace C a.val
  solves : ∀ a ξ, minkowskiData (blockSpace C a.val) ξ →
    IsIntrinsicArea (fun _ ↦ body a ξ) a.val (blockSpace C a.val) ξ
  poly : ∀ a ξ, minkowskiData (blockSpace C a.val) ξ → (supp ξ).Finite → isPoly (body a ξ)
  continuous : ∀ a (ξj : ℕ → Area (k+2)) ξ, minkowskiData (blockSpace C a.val) ξ →
    (∀ j, minkowskiData (blockSpace C a.val) (ξj j)) → Tendsto ξj atTop (𝓝 ξ) →
    Tendsto (fun j ↦ body a (ξj j)) atTop (𝓝 (body a ξ))

/-- Classical inputs about mixed area measures. The last clause is the
intrinsic-measure invariance of Part I (Lemma critical-measures), applied
successively to disjoint blocks. -/
structure AreaContinuity (C : Refs k) (μ : Area (k+2)) : Prop where
  intrinsic : ∀ a : MaxBlock C, ∃ ξ : Area (k+2),
    IsIntrinsicArea C a.val (blockSpace C a.val) ξ ∧ minkowskiData (blockSpace C a.val) ξ
  exists_area : ∀ D : Refs k, ∃ ν : Area (k+2), IsArea D (ball _) ν
  weak : ∀ (Dj : ℕ → Refs k) (D : Refs k) (νj : ℕ → Area (k+2)) (ν : Area (k+2)),
    refsTendsto Dj D → (∀ j, IsArea (Dj j) (ball _) (νj j)) →
    IsArea D (ball _) ν → Tendsto νj atTop (𝓝 ν)
  intrinsic_single : ∀ (a : MaxBlock C) (T T' : Refs k) (A : Body (k+2)) (ξ : Area (k+2)),
    (∀ i, i ∉ a.val → T i = T' i) → (∀ i ∈ a.val, T i = C i) →
    A.carrier ⊆ (blockSpace C a.val : Set _) → (∀ i ∈ a.val, T' i = A) →
    IsIntrinsicArea C a.val (blockSpace C a.val) ξ →
    IsIntrinsicArea T' a.val (blockSpace C a.val) ξ →
    IsArea T (ball _) μ → IsArea T' (ball _) μ

/-- Iterate Part I's one-block intrinsic-measure invariance. -/
theorem AreaContinuity.intrinsic_invariance {C : Refs k} {μ : Area (k+2)}
    (H : AreaContinuity C μ) (hc : Critical C) (hμ : IsArea C (ball _) μ)
    (D : Refs k) (ho : outsideFixed C D)
    (hin : ∀ a : MaxBlock C, ∃ A ξ, A.carrier ⊆ (blockSpace C a.val : Set _) ∧
      (∀ i ∈ a.val, D i = A) ∧ IsIntrinsicArea C a.val (blockSpace C a.val) ξ ∧
      IsIntrinsicArea D a.val (blockSpace C a.val) ξ) : IsArea D (ball _) μ := by
  classical
  let mix (I : Finset (MaxBlock C)) : Refs k := fun i ↦
    if ∃ a ∈ I, i ∈ a.val then D i else C i
  have all (I : Finset (MaxBlock C)) : IsArea (mix I) (ball _) μ := by
    induction I using Finset.induction_on with
    | empty => simpa [mix] using hμ
    | @insert a I ha ih =>
      obtain ⟨A,ξ,hA,hon,hξC,hξD⟩ := hin a
      have hnew (i : Fin k) (hi : i ∈ a.val) : mix (insert a I) i = D i :=
        if_pos ⟨a, Finset.mem_insert_self _ _, hi⟩
      apply H.intrinsic_single a _ _ A ξ _ _ hA (fun i hi ↦ (hnew i hi).trans (hon i hi)) hξC
        (intrinsicArea_congr_on (fun i hi ↦ (hnew i hi).symm) hξD) ih
      · intro i hi
        change (if ∃ b ∈ I, i ∈ b.val then _ else _) =
          (if ∃ b ∈ insert a I, i ∈ b.val then _ else _)
        have he : (∃ b ∈ insert a I, i ∈ b.val) ↔ ∃ b ∈ I, i ∈ b.val := by
          constructor
          · rintro ⟨b, hb, hib⟩
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact (hi hib).elim
            · exact ⟨b,hb,hib⟩
          · rintro ⟨b,hb,hib⟩
            exact ⟨b,Finset.mem_insert_of_mem hb,hib⟩
        simp only [he]
      · intro i hi
        apply if_neg
        rintro ⟨b,hb,hib⟩
        exact ha (maxBlock_eq_of_common_index hc b a hib hi ▸ hb)
  have heq : mix Finset.univ = D := by
    funext i
    by_cases h : ∃ a : MaxBlock C, i ∈ a.val
    · obtain ⟨a,ha⟩ := h
      exact if_pos ⟨a,Finset.mem_univ _,ha⟩
    · have he : ¬ ∃ a ∈ (Finset.univ : Finset (MaxBlock C)), i ∈ a.val :=
        fun ⟨a,_,ha⟩ ↦ h ⟨a,ha⟩
      exact (if_neg he).trans (ho i (not_exists.mp h)).symm
  exact heq ▸ all Finset.univ

/-- The simultaneous approximation after the block measures have been
approximated by finite measures with exact first moment. In particular this
step proves eventual spanning and constructs all admissible replacements. -/
theorem criticalMeasureApproximation_of_atomic {C : Refs k} {μ : Area (k+2)}
    (hc : Critical C) (hμ : IsArea C (ball _) μ) (M : BlockMinkowski C)
    (H : AreaContinuity C μ)
    (atomic : ∀ ξ : Area (k+2), ∃ ν : ℕ → Area (k+2), (∀ j, (supp (ν j)).Finite) ∧
      (∀ j, supp (ν j) ⊆ supp ξ) ∧
      (∀ j, (∫ u : Dir (k+2), (u : Space (k+2)) ∂(ν j : Measure (Dir (k+2)))) =
        ∫ u : Dir (k+2), (u : Space (k+2)) ∂(ξ : Measure (Dir (k+2)))) ∧
      Tendsto ν atTop (𝓝 ξ)) : CriticalMeasureApproximation C μ := by
  classical
  choose ξ hξ hdata using H.intrinsic
  choose ν hfin hsub hmoment hweak using fun a ↦ atomic (ξ a)
  have ev a := eventually_supportSpan_eq (hweak a) (hsub a)
  choose m hm using fun a ↦ eventually_atTop.mp (ev a)
  let η (a : MaxBlock C) j := ν a (j + m a)
  have hη a j : minkowskiData (blockSpace C a.val) (η a j) := by
    exact ⟨(hm a _ (Nat.le_add_left _ _)).trans (hdata a).1,
      (hmoment a _).trans (hdata a).2⟩
  have hηweak a : Tendsto (η a) atTop (𝓝 (ξ a)) := (hweak a).comp (tendsto_add_atTop_nat _)
  let A a j := M.body a (η a j)
  let B a := M.body a (ξ a)
  let Dj j := replaceAll C (fun a ↦ A a j)
  let D := replaceAll C B
  have hOn a i (hi : i ∈ a.val) (j : ℕ) : Dj j i = A a j := replaceAll_on hc _ a hi
  have hLim a i (hi : i ∈ a.val) : D i = B a := replaceAll_on hc _ a hi
  have hpoly j : polyReplacement C (Dj j) := by
    refine ⟨⟨replaceAll_outside _ _, ?_⟩, ?_⟩
    · intro a
      refine ⟨A a j, M.contained _ _ (hη a j), M.full _ _ (hη a j),
        fun i hi ↦ hOn a i hi j, ξ a, η a j, hξ a, ?_, hsub a _⟩
      exact intrinsicArea_congr_on (fun i hi ↦ (hOn a i hi j).symm) (M.solves _ _ (hη a j))
    · intro a i hi
      rw [hOn a i hi j]
      exact M.poly _ _ (hη a j) (hfin a _)
  have hD : IsArea D (ball _) μ := by
    apply H.intrinsic_invariance hc hμ _ (replaceAll_outside _ _)
    intro a
    refine ⟨B a, ξ a, M.contained _ _ (hdata a), hLim a, hξ a, ?_⟩
    exact intrinsicArea_congr_on (fun i hi ↦ (hLim a i hi).symm) (M.solves _ _ (hdata a))
  have hDlim : refsTendsto Dj D := by
    intro i
    change Tendsto (fun j ↦ Metric.hausdorffDist (↑(Dj j i) : Set (Space (k+2))) (↑(D i) : Set (Space (k+2)))) atTop (𝓝 0)
    simp only [ConvexBody.hausdorffDist_coe]
    rw [← tendsto_iff_dist_tendsto_zero]
    by_cases h : ∃ a : MaxBlock C, i ∈ a.val
    · obtain ⟨a,ha⟩ := h
      simp_rw [hOn a i ha, hLim a i ha]
      exact M.continuous a _ _ (hdata a) (hη a) (hηweak a)
    · have ho : ∀ a : MaxBlock C, i ∉ a.val := not_exists.mp h
      simp_rw [show ∀ j, Dj j i = C i from fun j ↦ replaceAll_outside C _ i ho,
        show D i = C i from replaceAll_outside C _ i ho]
      exact tendsto_const_nhds
  choose σ hσ using fun j ↦ H.exists_area (Dj j)
  exact ⟨Dj, σ, hpoly, hσ, H.weak _ _ _ _ hDlim hσ hD⟩

set_option synthInstance.maxHeartbeats 160000 in
/-- The manuscript lemma with the classical Minkowski and mixed-area facts
as explicit inputs. The positive atomic approximation and stability of the
spanning property are proved in Lean. -/
theorem criticalMeasureApproximation {C : Refs k} {μ : Area (k+2)}
    (hc : Critical C) (hμ : IsArea C (ball _) μ) (M : BlockMinkowski C)
    (H : AreaContinuity C μ) : CriticalMeasureApproximation C μ := by
  apply criticalMeasureApproximation_of_atomic hc hμ M H
  intro ξ
  obtain ⟨ψ,hψ⟩ := TopologicalSpace.exists_dense_seq C(Dir (k+2), ℝ)
  let normal : C(Dir (k+2), Space (k+2)) := ⟨Subtype.val, continuous_subtype_val⟩
  exact weakFiniteAtomicApproximation ξ normal ψ hψ

end AFPart2.Geometry
