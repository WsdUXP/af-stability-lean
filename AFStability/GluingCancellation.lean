import AFStability.GluingSplit

/-! The two tests required of a corner correction follow from Part I
projection on unchanged blocks and dimension vanishing on the opposite
changed block, after indexing the two replacements in ambient coordinates. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
namespace AFStability.Gluing
variable {k : ℕ}

theorem Decomposition.remove {C : Refs k} {a b : MaxBlock C} {ξ : Unchanged a b → Area (k+2)}
    {r : Virtual (k+2)} (V : Decomposition C a b ξ r)
    (D : Refs k) (t : MaxBlock C) (X : Body (k+2))
    (other : ∀ j, j ≠ t → form D (V.z j) (atom X) = 0) : form D (r-V.z t) (atom X) = 0 := by
  classical
  let v := atom (pointBody V.s) + ∑ j, V.z j
  have point : virtualTrace _ (atom (pointBody V.s)) = lin _ V.s := by
    ext x; change eval (atom (pointBody _)) x = _; simp; rfl
  have hv : virtualTrace _ r = virtualTrace _ v := by simp [v,point,V.expansion]
  have hzero : eval (r-v) = 0 := by
    have e : eval r = eval v := congrArg DFunLike.coe hv
    simp [e]
  have h := PartI.zero_eval D _ hzero (atom X)
  have sum : (∑ j, form D (V.z j) (atom X)) = form D (V.z t) (atom X) :=
    Finset.sum_eq_single t (fun j _ hj => other j hj) (by simp)
  have p := area_centered_point D X _ (PartI.area_spec D X) V.s
  rw [← supportFn_pointBody,PartI.area_spec D X] at p
  have hp := (mul_eq_zero.mp p).resolve_left (by positivity)
  simpa [v,sum,LinearMap.sum_apply,hp] using h

/-- Scalar block projection for unchanged reference bodies, including under
simultaneous replacement of the other two blocks. -/
def UnchangedProjection (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2)) : Prop :=
  ∀ i j (t : Unchanged a b) (X : Body (k+2)), ∃ c : ℝ, ∀ z ∈ blockVirtual (blockSpace C t.val.val),
    form (pairRefs C a b i j) z (atom X) = c * blockIntegral (ξ t) z

/-- The two index equalities say that another full replacement of a changed
block is again a tuple in the same original replacement family. -/
structure CornerCharts (C : Refs k) (a b : MaxBlock C) (D : Refs k) where
  testA : Probe D (blockSpace C a.val) (ballOf C b)
  testB : Probe D (blockSpace C b.val) (ballOf C a)
  changeA : ∀ K, direction K = ⊤ → ∃ i j, intrinsicReplacement D testA.index testA.chart K = pairRefs C a b i j
  changeB : ∀ K, direction K = ⊤ → ∃ i j, intrinsicReplacement D testB.index testB.chart K = pairRefs C a b i j

theorem cornerFromCharts {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (ξ : Unchanged a b → Area (k+2)) (hξ : ∀ t, IsIntrinsicArea C t.val.val (blockSpace C t.val.val) (ξ t))
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b))
    (H : CornerCharts C a b (pairRefs C a b i j)) (proj : UnchangedProjection C a b ξ)
    (ha : orthogonalSupport (blockSpace C a.val) (PartI.area (pairRefs C a b i j) (ballOf C a)))
    (hb : orthogonalSupport (blockSpace C b.val) (PartI.area (pairRefs C a b i j) (ballOf C b))) :
    Nonempty (CornerGeometry C a b ξ (pairRefs C a b i j)) := by
  classical
  refine ⟨⟨H.testA,H.testB,?_,?_,ha,hb,?_⟩⟩
  · intro g hg K hK
    obtain ⟨x,y,h⟩ := H.changeA K hK
    rw [h]; exact (hg x y).2
  · intro g hg K hK
    obtain ⟨x,y,h⟩ := H.changeB K hK
    rw [h]; exact (hg x y).1
  · intro r hr
    obtain ⟨V⟩ := split_replacement hc a b ξ hξ i j r hr
    let ψ (t : MaxBlock C) := virtualTrace _ (V.z t)
    let w := lin _ V.s + ∑ t : Unchanged a b, ψ t.val
    have hw : w ∈ unchangedSpace C a b ξ :=
      ⟨V.s,fun t => ψ t.val,rfl,fun t => ⟨V.z t.val,⟨V.local_mem t.val,V.zero_moment t⟩,rfl⟩⟩
    refine ⟨⟨w,hw⟩,V.z a,V.z b,V.local_mem a,V.local_mem b,?_,?_,?_⟩
    · rw [V.expansion]
      change lin _ V.s + ∑ t, ψ t = (lin _ V.s + ∑ t : Unchanged a b, ψ t.val) + ψ a + ψ b
      rw [← sum_except_pair a b hab ψ]
      abel
    · intro K hK
      obtain ⟨x,y,e⟩ := H.changeA K hK
      rw [e]
      apply V.remove
      intro t hta
      by_cases htb : t = b
      · subst t
        exact local_pairing_zero b (PartI.dimension_criterion _) ((pairRefs_spaces hc a b x y).2 b).le
          _ (V.local_mem b)
      · let u : Unchanged a b := ⟨t,hta,htb⟩
        obtain ⟨c,hc'⟩ := proj x y u (ballOf C b)
        exact (hc' _ (V.local_mem t)).trans (by rw [V.zero_moment u,mul_zero])
    · intro K hK
      obtain ⟨x,y,e⟩ := H.changeB K hK
      rw [e]
      apply V.remove
      intro t htb
      by_cases hta : t = a
      · subst t
        exact local_pairing_zero a (PartI.dimension_criterion _) ((pairRefs_spaces hc a b x y).2 a).le
          _ (V.local_mem a)
      · let u : Unchanged a b := ⟨t,hta,htb⟩
        obtain ⟨c,hc'⟩ := proj x y u (ballOf C a)
        exact (hc' _ (V.local_mem t)).trans (by rw [V.zero_moment u,mul_zero])

end AFStability.Gluing
