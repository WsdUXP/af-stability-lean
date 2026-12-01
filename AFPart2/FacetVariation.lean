import AFPart2.BlockCharts

/-! The common geometric inputs for finite facet variations in Sections 5 and
6. Traces on the ambient support follow from the scalar projection formula
applied to the *absolute value* of a block virtual body. The construction
explicitly includes directions orthogonal to the block. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFPart2.Geometry
variable {n k : ℕ}

/-- The absolute value of a block virtual body is again block-generated. -/
theorem blockVirtual_abs (E : Submodule ℝ (Space n)) {f : Virtual n} (hf : f ∈ blockVirtual E) :
    ∃ g ∈ blockVirtual E, ∀ u, eval g u = |eval f u| := by
  obtain ⟨K,L,hK,hL,he⟩ := eval_is_block_difference E hf
  let M := hullOfTwo K L
  have hM : M.carrier ⊆ E :=
    closure_minimal (convexHull_min (union_subset hK hL) E.convex) E.closed_of_finiteDimensional
  refine ⟨(2:ℝ) • atom M - atom K - atom L, (blockVirtual E).sub_mem
    ((blockVirtual E).sub_mem ((blockVirtual E).smul_mem _ (atom_mem_blockVirtual hM))
      (atom_mem_blockVirtual hK)) (atom_mem_blockVirtual hL), ?_⟩
  intro u
  simp only [map_sub,map_smul,eval_atom,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    he,M,supportFn_hullOfTwo]
  by_cases h : supportFn K u ≤ supportFn L u
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (le_of_not_ge h),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring

/-- Scalar block projection on genuine bodies extends to virtual bodies in
the same subspace, including those built by finite facet interpolation. -/
theorem finiteFacetProjection {E : Submodule ℝ (Space n)} (p : Finset (Dir n)) (b : ↥p → ℝ)
    (μ : Area n) (t : ℝ)
    (proj : ∀ K : Body n, K.carrier ⊆ E →
      (∫ u, supportFn K u ∂(μ : Measure (Dir n))) = t * ∑ i : p, b i * supportFn K i.val)
    {z : Virtual n} (hz : z ∈ blockVirtual E) :
    (∫ u, eval z u ∂(μ : Measure (Dir n))) = t * ∑ i : p, b i * eval z i.val := by
  obtain ⟨K,L,hK,hL,he⟩ := eval_is_block_difference E hz
  have hI (X : Body n) : Integrable (supportFn X) (μ : Measure (Dir n)) := by
    simpa using integrable_eval (atom X) μ
  simp only [he,Pi.sub_apply,integral_sub (hI K) (hI L),mul_sub,Finset.sum_sub_distrib,
    proj K hK,proj L hL]

/-- Common trace implication used in both sections. Ambient support directions
are unrestricted. In particular no normalization of a projected direction
is needed when that projection vanishes. -/
theorem blockTrace_of_facet_projection {E : Submodule ℝ (Space n)} (p : Finset (Dir n))
    (b : ↥p → ℝ) (μ : Area n) (t : ℝ)
    (proj : ∀ K : Body n, K.carrier ⊆ E →
      (∫ u, supportFn K u ∂(μ : Measure (Dir n))) = t * ∑ i : p, b i * supportFn K i.val)
    {z : Virtual n} (hz : z ∈ blockVirtual E) (hzero : ∀ i : p, eval z i.val = 0) :
    ∀ u ∈ supp μ, eval z u = 0 := by
  obtain ⟨g,hg,he⟩ := blockVirtual_abs E hz
  have h := finiteFacetProjection p b μ t proj hg
  simp only [he,hzero,abs_zero,mul_zero,Finset.sum_const_zero] at h
  exact eq_zero_on_support_of_absIntegral_eq_zero μ (⟨eval z,continuous_eval z⟩ : C(Dir n,ℝ)) h

/-- The intrinsic facet measure alone. The support-transfer assertion is
derived below from projection. -/
structure IntrinsicFacetData (C : Refs k) (a : MaxBlock C) where
  faces : Finset (Dir (k+2))
  inside : ∀ i : faces, (i.val : Space (k+2)) ∈ blockSpace C a.val
  weights : ↥faces → ℝ
  pos : ∀ i, 0 < weights i
  centered : ∑ i : faces, weights i • (⟨(i.val : Space (k+2)), inside i⟩ : blockSpace C a.val) = 0
  span : Submodule.span ℝ (range (fun i : faces =>
    (⟨(i.val : Space (k+2)), inside i⟩ : blockSpace C a.val))) = ⊤
  formula : ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
    ∑ i : faces, weights i * supportFn K i.val =
      (Module.finrank ℝ (blockSpace C a.val) : ℝ) * intrinsic C a K

/-- The same classical one-block variation in the two uses. In §6 the
additional predicate records admissibility with respect to the original
collection. In §5 the other blocks may contain distinct fixed polytopes.
The domination clause is the order implication in Lemma critical-measures.
The scalar mixed-volume formula is tested on genuine bodies only. -/
def FacetChanges {C : Refs k} {a : MaxBlock C} (F : IntrinsicFacetData C a)
    (μ : Area (k+2)) (allowed : Refs k → Prop) : Prop :=
  ∀ w : F.faces → ℝ, (∀ i, 0 < w i) →
    ∑ i, w i • (⟨(i.val : Space (k+2)), F.inside i⟩ : blockSpace C a.val) = 0 →
    ∃ (D : Refs k) (ν : Area (k+2)) (c : ℝ), allowed D ∧ IsArea D (ball _) ν ∧
      (∃ B : ENNReal, B ≠ ⊤ ∧ (ν : Measure (Dir (k+2))) ≤ B • (μ : Measure (Dir (k+2)))) ∧
      (∀ (b : MaxBlock C), b ≠ a → ∀ i ∈ b.val, D i = C i) ∧ 0 < c ∧
      ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
        mv D K (ball _) = c * ∑ i, w i * supportFn K i.val

/-- Both the support inclusion and the virtual-body moment formula follow
from the geometric data of one facet variation. -/
private theorem FacetChanges.toVariation {C : Refs k} {a : MaxBlock C} {F : IntrinsicFacetData C a}
    {μ : Area (k+2)} {allowed : Refs k → Prop} (h : FacetChanges F μ allowed)
    (w : F.faces → ℝ) (hw : ∀ i, 0 < w i)
    (hb : ∑ i, w i • (⟨(i.val : Space (k+2)), F.inside i⟩ : blockSpace C a.val) = 0) :
    ∃ (D : Refs k) (ν : Area (k+2)) (t : ℝ), allowed D ∧ IsArea D (ball _) ν ∧
      supp ν ⊆ supp μ ∧ (∀ (b : MaxBlock C), b ≠ a → ∀ i ∈ b.val, D i = C i) ∧ 0 < t ∧
      ∀ v ∈ blockVirtual (blockSpace C a.val),
        (∫ u, eval v u ∂(ν : Measure (Dir (k+2)))) = t * ∑ i, w i * eval v i.val := by
  obtain ⟨D,ν,c,hadm,hν,⟨B,_,hdom⟩,ho,hc,hproj⟩ := h w hw hb
  refine ⟨D,ν,(k+2 : ℕ)*c,hadm,hν,(Measure.absolutelyContinuous_of_le hdom).trans
    Measure.smul_absolutelyContinuous |>.support_mono,ho,mul_pos (by positivity) hc,?_⟩
  intro v hv
  apply finiteFacetProjection F.faces w ν _ _ hv
  intro K hK
  rw [hν K,hproj K hK,mul_assoc]

/-- Constructing all §5 facet/trace fields from the discrete intrinsic measure,
the projection formula, and the one-block variation on genuine bodies. -/
def IntrinsicFacetData.toFixed {C : Refs k} {a : MaxBlock C} (F : IntrinsicFacetData C a)
    (projection : ∀ D : Refs k, (∀ i ∈ a.val, D i = C i) →
      ∃ t : ℝ, ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
      mv D K (ball _) = t * intrinsic C a K) : FixedBlockFacets C a where
  faces := F.faces
  inside := F.inside
  weights := F.weights
  pos := F.pos
  centered := F.centered
  span := F.span
  intrinsic := F.formula
  trace := by
    intro D ν hs hν z hz hi
    obtain ⟨t,ht⟩ := projection D (fun i h => (hs.2.2 a i h).symm)
    let d : ℝ := Module.finrank ℝ (blockSpace C a.val)
    have hd : d ≠ 0 := by dsimp [d]; rw [a.property.1.2]; positivity
    apply blockTrace_of_facet_projection F.faces F.weights ν ((k+2 : ℕ) * t / d) _ hz hi
    intro K hK
    rw [hν K,ht K hK,F.formula K hK]
    change _ = _ / d * (d * _)
    field_simp

theorem FacetChanges.fixed {C : Refs k} {a : MaxBlock C} {F : IntrinsicFacetData C a}
    {μ : Area (k+2)} {proj} (h : FacetChanges F μ (fun _ => True)) :
    FixedFacetVariation μ (F.toFixed proj) := by
  intro w hw hb
  obtain ⟨D,ν,t,_,hν,hs,ho,ht,he⟩ := h.toVariation w hw hb
  exact ⟨D,ν,t,hν,hs,ho,ht,he⟩

/-- Constructing the §6 polytopal-replacement interface from the same facet
data, using the permitted admissible replacement predicate for this section. -/
def IntrinsicFacetData.toReplacement {C D : Refs k} {a : MaxBlock D} (F : IntrinsicFacetData D a)
    {μ : Area (k+2)} (hμ : IsArea D (ball _) μ)
    (proj : ∀ D' : Refs k, (∀ i ∈ a.val, D' i = D i) →
      ∃ t : ℝ, ∀ K : Body (k+2), K.carrier ⊆ blockSpace D a.val →
        mv D' K (ball _) = t * intrinsic D a K)
    (changes : FacetChanges F μ (fullReplacement C)) : BlockFacetVariation C D μ a where
  faces := F.faces
  inside := F.inside
  base := F.weights
  pos := F.pos
  centered := F.centered
  trace := (F.toFixed proj).trace D μ
    ⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,fun _ _ _ => rfl⟩ hμ
  realize := changes.toVariation

/-- Order comparison in the positive linear dependence of the ambient mixed
area measure on a finite intrinsic measure. Linearity is only needed on the
cone of *positive, balanced* facet weights. -/
theorem positiveFacetDomination {ι E X : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace X] (L : (ι → ℝ) →ₗ[ℝ] E) (A : (ι → ℝ) → Measure X)
    (sumLaw : ∀ b c, (∀ i, 0 < b i) → L b = 0 → (∀ i, 0 < c i) → L c = 0 →
      A (b + c) = A b + A c)
    (scaleLaw : ∀ b, (∀ i, 0 < b i) → L b = 0 → ∀ t : ℝ, 0 < t →
      A (t • b) = ENNReal.ofReal t • A b)
    (b w : ι → ℝ) (hb : ∀ i, 0 < b i) (hb0 : L b = 0)
    (hw : ∀ i, 0 < w i) (hw0 : L w = 0) :
    ∃ B : ENNReal, B ≠ ⊤ ∧ A w ≤ B • A b := by
  classical
  let t := 1 + ∑ i, w i / b i
  have tn : 0 < t := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (div_pos (hw i) (hb i)).le)
    dsimp [t]; linarith
  let c := t • b - w
  have hc (i : ι) : 0 < c i := by
    have hi : w i / b i ≤ ∑ j, w j / b j :=
      Finset.single_le_sum (fun j _ => (div_pos (hw j) (hb j)).le) (Finset.mem_univ i)
    have ht : w i / b i < t := by dsimp [t]; linarith
    exact sub_pos.mpr ((div_lt_iff₀ (hb i)).mp ht)
  have hc0 : L c = 0 := by simp [c,hb0,hw0]
  have he : w + c = t • b := by dsimp [c]; abel
  have hadd := sumLaw w c hw hw0 hc hc0
  rw [he,scaleLaw b hb hb0 t tn] at hadd
  refine ⟨ENNReal.ofReal t,ENNReal.ofReal_ne_top,?_⟩
  rw [hadd]
  exact Measure.le_add_right le_rfl

/-- Positive linear dependence and Minkowski realization on the finite
balanced weights imply the single-block input used in both sections. -/
theorem facetChanges_of_positive_linear_dependence {C : Refs k} {a : MaxBlock C}
    (F : IntrinsicFacetData C a) (μ : Area (k+2)) (allowed : Refs k → Prop)
    (ambient : (F.faces → ℝ) → Measure (Dir (k+2)))
    (original : ambient F.weights = (μ : Measure (Dir (k+2))))
    (balance : (F.faces → ℝ) →ₗ[ℝ] (blockSpace C a.val))
    (hbal : ∀ w, balance w = ∑ i, w i •
      (⟨(i.val : Space (k+2)), F.inside i⟩ : blockSpace C a.val))
    (add : ∀ b c, (∀ i, 0 < b i) → balance b = 0 → (∀ i, 0 < c i) → balance c = 0 →
      ambient (b + c) = ambient b + ambient c)
    (scale : ∀ b, (∀ i, 0 < b i) → balance b = 0 → ∀ t : ℝ, 0 < t →
      ambient (t • b) = ENNReal.ofReal t • ambient b)
    (realize : ∀ w : F.faces → ℝ, (∀ i, 0 < w i) → balance w = 0 →
      ∃ (D : Refs k) (ν : Area (k+2)) (c : ℝ), allowed D ∧ IsArea D (ball _) ν ∧
        (ν : Measure (Dir (k+2))) = ambient w ∧
        (∀ (b : MaxBlock C), b ≠ a → ∀ i ∈ b.val, D i = C i) ∧ 0 < c ∧
        ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
          mv D K (ball _) = c * ∑ i, w i * supportFn K i.val) :
    FacetChanges F μ allowed := by
  intro w hw hwb
  have h0 := (hbal _).trans hwb
  obtain ⟨D,ν,c,hD,hν,hA,ho,hc,hproj⟩ := realize w hw h0
  obtain ⟨B,hB,hdom⟩ := positiveFacetDomination balance ambient add scale F.weights w
    F.pos ((hbal _).trans F.centered) hw h0
  exact ⟨D,ν,c,hD,hν,⟨B,hB,by simpa [hA,← original] using hdom⟩,ho,hc,hproj⟩

/-- Forgetting extra admissibility restrictions on a realization. -/
theorem FacetChanges.mono {C : Refs k} {a : MaxBlock C} {F : IntrinsicFacetData C a}
    {μ : Area (k+2)} {P Q : Refs k → Prop} (h : FacetChanges F μ P)
    (hp : ∀ D, P D → Q D) : FacetChanges F μ Q := by
  intro w hw hb
  obtain ⟨D,ν,c,hd,hν,hdom,hother,hpos,hId⟩ := h w hw hb
  exact ⟨D,ν,c,hp D hd,hν,hdom,hother,hpos,hId⟩

/-- Common facet hypothesis for the global assembly. The last condition
says that a change of positive weights on one fixed intrinsic support
preserves admissibility with respect to any collection previously replaced. -/
structure AmbientFacetGeometry (k : ℕ) where
  data : ∀ (D : Refs k), Critical D → allBlocksPoly D → ∀ a : MaxBlock D, IntrinsicFacetData D a
  changes : ∀ (D : Refs k) (hc : Critical D) (hp : allBlocksPoly D) (a : MaxBlock D)
    (μ : Area (k+2)), IsArea D (ball _) μ →
    FacetChanges (data D hc hp a) μ
      (fun D' => ∀ C : Refs k, Critical C → polyReplacement C D → fullReplacement C D')

theorem AmbientFacetGeometry.fixed (H : AmbientFacetGeometry k)
    (proj : ∀ (D D' : Refs k) (b : MaxBlock D), (∀ i ∈ b.val, D' i = D i) →
      ∃ c : ℝ, ∀ K : Body (k+2), K.carrier ⊆ (blockSpace D b.val : Set _) →
        mv D' K (ball _) = c * intrinsic D b K)
    (D : Refs k) (hc : Critical D) (ν : Area (k+2)) (hν : IsArea D (ball _) ν)
    (hp : allBlocksPoly D) (a : MaxBlock D) : ∃ F : FixedBlockFacets D a, FixedFacetVariation ν F := by
  let F := H.data D hc hp a
  let p := fun D' => proj D D' a
  refine ⟨F.toFixed p, ?_⟩
  exact (H.changes D hc hp a ν hν |>.mono (fun _ _ => True.intro)).fixed

theorem AmbientFacetGeometry.replacement (H : AmbientFacetGeometry k)
    (proj : ∀ (D D' : Refs k) (b : MaxBlock D), (∀ i ∈ b.val, D' i = D i) →
      ∃ c : ℝ, ∀ K : Body (k+2), K.carrier ⊆ (blockSpace D b.val : Set _) →
        mv D' K (ball _) = c * intrinsic D b K)
    (C : Refs k) (hc : Critical C) (D : Refs k) (r : polyReplacement C D)
    (ν : Area (k+2)) (hν : IsArea D (ball _) ν) (a : MaxBlock D) :
    Nonempty (BlockFacetVariation C D ν a) := by
  have hg := (fullReplacement_spaces r.1).1
  have hd := critical_of_blockDimensions_le hc (fun b => Submodule.finrank_mono
    (iSup₂_mono (fun i (_ : i ∈ b) => hg i)))
  let hp := allBlocksPoly_of_polyReplacement hc r
  exact ⟨(H.data D hd hp a).toReplacement hν (fun D' => proj D D' a)
    ((H.changes _ hd hp a ν hν).mono (fun _ h => h C hc r))⟩

end AFPart2.Geometry
