import AFStability.GluingCorners
import AFStability.Normalization
import AFStability.PartI

/-! Geometry of the correction space used in the three-corner argument. -/
open AFPart2 AFPart2.Geometry MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace AFStability.Gluing

variable {k n : ℕ}

private def moment (ξ : Area (k+2)) : Virtual (k+2) →ₗ[ℝ] ℝ where
  toFun := blockIntegral ξ
  map_add' f g := by simp [blockIntegral,integral_add (integrable_eval f ξ) (integrable_eval g ξ)]
  map_smul' t f := by simp [blockIntegral, smul_eq_mul, integral_const_mul]

/-- The subspace of continuous functions arising from intrinsic-moment-zero
virtual bodies in a fixed maximal critical block. -/
def component (C : Refs k) (a : MaxBlock C) (ξ : Area (k+2)) :
    Submodule ℝ (Fn (k+2)) :=
  (blockVirtual (blockSpace C a.val) ⊓ (moment ξ).ker).map (virtualTrace _)

theorem mem_component_iff {C : Refs k} {a : MaxBlock C} {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (f : Fn (k+2)) :
    f ∈ component C a ξ ↔ Degenerate C a f := by
  constructor
  · rintro ⟨z,⟨hz,hm⟩,rfl⟩
    exact degenerate_of_zero_intrinsic a hi hz hm
  · rintro ⟨K,L,hK,hL,he,ht⟩
    let z := atom K - atom L
    refine ⟨z,⟨Submodule.sub_mem _ (atom_mem_blockVirtual hK) (atom_mem_blockVirtual hL),?_⟩,?_⟩
    · change blockIntegral ξ (atom K-atom L) = 0
      have hk : Integrable (supportFn K) (ξ : Measure (Dir (k+2))) := by simpa using integrable_eval (atom K) ξ
      have hl : Integrable (supportFn L) (ξ : Measure (Dir (k+2))) := by simpa using integrable_eval (atom L) ξ
      change intrinsicFor C a.val (blockSpace C a.val) K = intrinsicFor C a.val (blockSpace C a.val) L at he
      simp only [blockIntegral,map_sub,eval_atom,Pi.sub_apply,integral_sub hk hl,hi.2 K hK,hi.2 L hL,he,sub_self]
    · ext u
      change eval (atom K-atom L) u = f u
      simp only [map_sub,eval_atom]
      exact congrFun ht.symm u

/-- Linear functions plus one term from each unchanged maximal critical set. -/
def expressions {ι : Type*} [Fintype ι] (B : ι → Submodule ℝ (Fn n)) : Submodule ℝ (Fn n) where
  carrier := {w | ∃ (s : Space n) (χ : ι → Fn n), w = lin n s + ∑ i, χ i ∧ ∀ i, χ i ∈ B i}
  zero_mem' := ⟨0,fun _ => 0,by simp,fun i => (B i).zero_mem⟩
  add_mem' := by
    rintro u v ⟨s,a,ha,ha'⟩ ⟨t,b,hb,hb'⟩
    refine ⟨s+t,fun i => a i+b i,?_,fun i => (B i).add_mem (ha' i) (hb' i)⟩
    rw [ha,hb,map_add,Finset.sum_add_distrib]; abel
  smul_mem' := by
    rintro t w ⟨s,χ,h,hχ⟩
    refine ⟨t • s,fun i => t • χ i,?_,fun i => (B i).smul_mem _ (hχ i)⟩
    rw [h,map_smul,smul_add,Finset.smul_sum]

theorem lin_mem_expressions {ι : Type*} [Fintype ι] (B : ι → Submodule ℝ (Fn n)) (s : Space n) :
    lin n s ∈ expressions B := ⟨s,fun _ => 0,by simp,fun i => (B i).zero_mem⟩

abbrev Unchanged {C : Refs k} (a b : MaxBlock C) := {i : MaxBlock C // i ≠ a ∧ i ≠ b}

def unchangedSpace (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2)) :=
  expressions (fun i : Unchanged a b => component C i.val (ξ i))

theorem mem_unchanged_iff (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2))
    (hi : ∀ i, IsIntrinsicArea C i.val.val (blockSpace C i.val.val) (ξ i))
    (w : Fn (k+2)) :
    w ∈ unchangedSpace C a b ξ ↔ ∃ (s : Space (k+2)) (χ : Unchanged a b → Fn (k+2)),
      w = lin _ s + ∑ i, χ i ∧ ∀ i, Degenerate C i.val (χ i) := by
  constructor
  · rintro ⟨s,χ,he,hχ⟩
    exact ⟨s,χ,he,fun i => (mem_component_iff (hi i) _).mp (hχ i)⟩
  · rintro ⟨s,χ,he,hχ⟩
    exact ⟨s,χ,he,fun i => (mem_component_iff (hi i) _).mpr (hχ i)⟩

theorem degenerate_zero_orthogonal {C : Refs k} {a : MaxBlock C}
    {f : Fn (k+2)} (hf : Degenerate C a f) (u : Dir (k+2))
    (hu : (u : Space (k+2)) ∈ (blockSpace C a.val)ᗮ) : f u = 0 := by
  obtain ⟨K,L,hK,hL,_,h⟩ := hf
  have van (P : Body (k+2)) (hP : P.carrier ⊆ (blockSpace C a.val : Set _)) :
      supportFn P u = 0 := by
    obtain ⟨p,hp,e⟩ := exists_supportPoint P u
    exact e.symm.trans (((blockSpace C a.val).mem_orthogonal _).mp hu p (hP hp))
  have he := congrFun h u
  simpa [van K hK,van L hL] using he

/-- The actual mixed area trace for a sum of the two testing bodies. -/
theorem area_add (D : Refs k) (X Y : Body (k+2)) :
    PartI.area D (X+Y) = PartI.area D X + PartI.area D Y := by
  apply isArea_unique (PartI.area_spec D _)
  intro K
  have hK (μ : Area (k+2)) : Integrable (supportFn K) (μ : Measure (Dir (k+2))) := by
    simpa using integrable_eval (atom K) μ
  rw [FiniteMeasure.toMeasure_add,integral_add_measure (hK _) (hK _),PartI.area_spec D X K,
    PartI.area_spec D Y K,mv_symm D K (X+Y),PartI.add D X Y K,mv_symm D X K,mv_symm D Y K,mul_add]

/-- Equality of projection factors for every test body, for instance after
an intrinsic-mass-preserving replacement, identifies the edge measures. -/
theorem area_eq_of_projection {D T : Refs k} (X : Body (k+2))
    (h : ∀ K, mv D K X = mv T K X) : PartI.area D X = PartI.area T X := by
  apply isArea_unique (PartI.area_spec D X)
  intro K
  rw [PartI.area_spec,h]

end AFStability.Gluing
