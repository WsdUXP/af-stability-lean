import AFStability.GluingCase
import AFStability.GluingCoordinateLaw

/-! A single virtual density for the quadratic mixed volume, valid when
the other distinguished block has already been replaced. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set Topology
namespace AFStability.Gluing
variable {k n d : ℕ}

private def transportChart {E F : Submodule ℝ (Space n)} (h : E = F) (e : Space d ≃ₗᵢ[ℝ] E) :
    Space d ≃ₗᵢ[ℝ] F := h ▸ e

private theorem embed_transport {E F : Submodule ℝ (Space n)} (h : E = F) (e : Space d ≃ₗᵢ[ℝ] E) (A : Body d) :
    embeddedBody (transportChart h e) A = embeddedBody e A := by subst F; rfl

private theorem restrict_transport {E F : Submodule ℝ (Space n)} (h : E = F) (e : Space d ≃ₗᵢ[ℝ] E) (z : Virtual n) :
    restrictedTrace (transportChart h e) z = restrictedTrace e z := by subst F; rfl

theorem CoordinateLaw.density {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] (P : CoordinateLaw C a e Ω)
    (D : Refs k) (hc : Critical D) (b : MaxBlock D) (hidx : b.val = a.val)
    (hspace : blockSpace D b.val = blockSpace C a.val) (hon : ∀ t ∈ a.val, D t = C t)
    (g : Virtual (k+2)) :
    ∃ f : Fn (k+2), Energy D g = AFStability.moment P.actual.original f ∧
      ∀ x, Energy (overwriteBlock D a (P.actual.body x).val) g =
        AFStability.moment (P.actual.sampled x) f := by
  let e' := transportChart hspace.symm e
  have original : PartI.IsCoordinateArea D b e' P.ξ := by
    intro K hK
    rw [restrict_transport]
    have eq := P.source K (hspace ▸ hK)
    have ih : intrinsic D b K = intrinsic C a K := by
      unfold intrinsic
      rw [hspace,hidx]
      exact intrinsicFor_congr hon _ K
    rw [ih]
    exact eq
  obtain ⟨r,h⟩ := critical_pair_density hc b e' g g
  obtain ⟨q,hq⟩ := extend_virtual_density e r
  let f := -q
  have minus (μ : Area d) : AFStability.moment (ambientMeasure e μ) f = -AFStability.moment μ (virtualTrace d r) := by
    rw [moment_ambient]
    have qe : f.comp (embeddedDirection e) = -(virtualTrace d r) := by
      rw [← hq]; rfl
    rw [qe]
    exact (momentLinear μ).map_neg _
  refine ⟨f,?_,?_⟩
  · rw [P.sourceEq,minus]
    exact congrArg Neg.neg (h D (fun _ _ => rfl) P.ξ (.unchanged (fun _ _ => rfl) original))
  · intro x
    rw [P.sampledEq,minus]
    apply congrArg Neg.neg
    apply h
    · intro t hnot
      simp only [overwriteBlock]
      exact if_neg (hidx ▸ hnot)
    · apply PartI.HasBlockMeasure.repeated (P.intrinsicBody x) (P.full x) _ (P.surface x)
      intro t ht
      rw [embed_transport]
      simp only [overwriteBlock,if_pos (hidx ▸ ht),P.bodyEq]

theorem CoordinateLaw.continuous_test {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] (P : CoordinateLaw C a e Ω) (f : Fn (k+2)) :
    Continuous fun x => AFStability.moment (P.actual.sampled x) f := by
  simp_rw [P.sampledEq,moment_ambient]
  exact P.continuous _

theorem overwrite_commute {C D : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (A B : Body (k+2)) :
    overwriteBlock (overwriteBlock D a A) b B = overwriteBlock (overwriteBlock D b B) a A := by
  funext t
  by_cases hm : t ∈ a.val
  · have hb : t ∉ b.val := fun ht => hab (maxBlock_eq_of_common_index hc a b hm ht)
    simp [overwriteBlock,hm,hb]
  · simp [overwriteBlock,hm]

end AFStability.Gluing
