import AFStability.AmbientProjection

noncomputable section
namespace AFStability.Gluing
open AFPart2 AFPart2.Geometry MeasureTheory Set
variable {k : ℕ}

def singleRef (C : Refs k) (a : MaxBlock C) (i : Option (LocalBody C a)) : Refs k :=
  i.elim C (fun A => overwriteBlock C a A.val)

theorem one_block_moments (C : Refs k) (hc : Critical C) (a : MaxBlock C)
    (X : Body (k+2)) (hpos : 0 < mv C (ballOf C a) X) :
    Nonempty (BlockMoments C a (atom X) (singleRef C a)) := by
  let E := blockSpace C a.val
  let T := singleRef C a
  have spaces (i : Option (LocalBody C a)) :
      (∀ j, direction (C j) ≤ direction (T i j)) ∧
      (∀ b : MaxBlock C, blockSpace (T i) b.val = blockSpace C b.val) := by
    cases i with
    | none => exact ⟨fun _ => le_rfl,fun _ => rfl⟩
    | some A => exact overwrite_geometry hc (fun _ => le_rfl) (fun _ => rfl) a A.property.2
  choose μ hμ using fun i => intrinsic_for_tuples hc (spaces i).1 (spaces i).2 a
  have out (i : Option (LocalBody C a)) (j : Fin k) (hj : j ∉ a.val) : T i j = C j := by
    cases i <;> simp [T,singleRef,overwriteBlock,hj]
  have adm (i : Option (LocalBody C a)) : T i = C ∨ ∃ A : Body (k+2), A.carrier ⊆ (E : Set _) ∧
      direction A = E ∧ ∀ j ∈ a.val, T i j = A := by
    cases i with
    | none => exact Or.inl rfl
    | some A => exact Or.inr ⟨A.val,A.property.1,A.property.2,fun j hj => by simp [T,singleRef,overwriteBlock,hj]⟩
  let c := PartI.projectionCoefficient C a.val E X
  have proj (i) (z : Virtual (k+2)) (hz : z ∈ blockVirtual E) :
      form (T i) z (atom X) = c * blockIntegral (μ i) z := by
    have localRefs (j : Fin k) (hj : j ∈ a.val) : direction (T i j) ≤ E := by
      change direction (T i j) ≤ blockSpace C a.val
      rw [← (spaces i).2 a]
      exact le_iSup₂_of_le j hj le_rfl
    rw [ambient_local_pairing _ _ E a.property.1.2 localRefs (hμ i) X z hz,
      PartI.projectionCoefficient_congr E X (out i)]
  have hc' : c ≠ 0 := by
    have h := proj none (atom (ballOf C a)) (atom_mem_blockVirtual (fun _ hx => hx.2))
    change form C (atom (ballOf C a)) (atom X) = _ at h
    intro hz
    rw [form_atom,hz,zero_mul] at h
    exact hpos.ne' h
  refine ⟨⟨μ,hμ,?_,c,hc',proj⟩⟩
  intro f
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0,(blockVirtual E).zero_mem,fun _ => by simp [blockIntegral]⟩
  | add v w hv hw =>
    obtain ⟨p,hp,he⟩ := hv
    obtain ⟨q,hq,he'⟩ := hw
    exact ⟨p+q,(blockVirtual E).add_mem hp hq,fun i => by
      simp only [map_add,LinearMap.add_apply,he i,he' i]
      simp [blockIntegral,integral_add (integrable_eval p _) (integrable_eval q _)]⟩
  | single K t =>
    obtain ⟨r,hr,h⟩ := PartI.block_density_ambient C hc a K X
    refine ⟨t • r,(blockVirtual E).smul_mem _ hr,fun i => ?_⟩
    rw [show Finsupp.single K t = t • atom K by simp [atom]]
    simp only [map_smul,LinearMap.smul_apply,form_atom,smul_eq_mul]
    change t * mv (T i) K X = blockIntegral (μ i) (t • r)
    rw [h (T i) (out i) (adm i) (μ i) (hμ i)]
    simp [blockIntegral, integral_const_mul]

/-- Comparing two reference tuples that differ only in a saturated block
scales the *whole* mixed area measure of its ball by a single factor. -/
theorem proportional_block_ball (C D : Refs k) (s : Finset (Fin k))
    (E : Submodule ℝ (Space (k+2))) (rank : Module.finrank ℝ E = s.card+1)
    (cLoc : ∀ i ∈ s, direction (C i) ≤ E) (dLoc : ∀ i ∈ s, direction (D i) ≤ E)
    (outside : ∀ i ∉ s, C i = D i) (X : Body (k+2)) (hx : 0 < mv D (subspaceBall E) X) :
    ∃ t : ℝ, ∀ z, form C z (atom (subspaceBall E)) = t * form D z (atom (subspaceBall E)) := by
  let B := subspaceBall E
  let d := intrinsicFor D s E B
  let c := intrinsicFor C s E B
  have hb : B.carrier ⊆ (E : Set _) := fun _ h => h.2
  have hd : d ≠ 0 := by
    intro h
    have hp := PartI.saturated_projection D s E rank dLoc B X hb
    change intrinsicFor D s E B = 0 at h
    rw [h,zero_mul,zero_div] at hp
    exact hx.ne' hp
  refine ⟨c/d,fun z => ?_⟩
  have he (K : Body (k+2)) : mv C K B = c/d * mv D K B := by
    rw [mv_symm C K B,mv_symm D K B, PartI.saturated_projection C s E rank cLoc B K hb,
      PartI.saturated_projection D s E rank dLoc B K hb,complementVolume_congr E outside K]
    change c * _ / _ = c / d * (d * _ / _)
    field_simp
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv,hw,mul_add]
  | single K t =>
    rw [show Finsupp.single K t = t • atom K by simp [atom]]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,form_atom]
    change t * mv C K B = c/d * (t * mv D K B)
    rw [he K]
    ring

end AFStability.Gluing
