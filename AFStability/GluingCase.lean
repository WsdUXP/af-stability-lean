import AFStability.GluingComparison
import AFStability.Duality
import AFStability.BlockInduction

/-! The concrete replacement cube and intrinsic-duality tests used to
remove the changed-block components of an equality correction. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
namespace AFStability.Gluing
variable {k : ℕ}

abbrev LocalBody (C : Refs k) (a : MaxBlock C) :=
  {A : Body (k+2) // A.carrier ⊆ (blockSpace C a.val : Set _) ∧ direction A = blockSpace C a.val}

def pairRefs (C : Refs k) (a b : MaxBlock C) (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    Refs k :=
  let D := i.elim C (fun A => overwriteBlock C a A.val)
  j.elim D fun B => overwriteBlock D b B.val

def Common (C : Refs k) (a b : MaxBlock C) (g : Virtual (k+2)) : Prop :=
  ∀ i j, form (pairRefs C a b i j) g (criticalBall C a) = 0 ∧
    form (pairRefs C a b i j) g (criticalBall C b) = 0

def ballOf (C : Refs k) (a : MaxBlock C) := subspaceBall (blockSpace C a.val)

/-- An intrinsic-duality chart for a chosen maximal block, with block space
identified in ambient coordinates after previous replacements. -/
structure Probe (D : Refs k) (E : Submodule ℝ (Space (k+2))) (X : Body (k+2)) where
  index : MaxBlock D
  same : blockSpace D index.val = E
  d : ℕ
  chart : Space d ≃ₗᵢ[ℝ] blockSpace D index.val
  measures : DualityFamily D index X chart
  existence : SurfaceAreaExistence d

def Probe.vanish {D : Refs k} {E : Submodule ℝ (Space (k+2))} {X : Body (k+2)}
    (p : Probe D E X) (z : Virtual (k+2)) : Prop :=
  ∀ A, direction A = ⊤ → form (intrinsicReplacement D p.index p.chart A) z (atom X) = 0

theorem Probe.compare {D : Refs k} {E : Submodule ℝ (Space (k+2))} {X : Body (k+2)}
    (p : Probe D E X) {z ψ : Virtual (k+2)} (hψ : ψ ∈ blockVirtual E)
    (test : p.vanish (z-ψ)) :
    ∃ t ∈ E, absIntegral (PartI.area D X) (virtualTrace _ ψ-lin _ t) ≤
      absIntegral (PartI.area D X) (virtualTrace _ z) := by
  obtain ⟨s,hs,h⟩ := intrinsic_duality p.index X p.measures p.existence z ψ
    (by rw [p.same]; exact hψ) test
  rw [isArea_unique p.measures.original (PartI.area_spec D X)] at h
  exact ⟨s,by rwa [← p.same],h⟩

theorem local_zero {E : Submodule ℝ (Space (k+2))} {z : Virtual (k+2)}
    (hz : z ∈ blockVirtual E) {μ : Area (k+2)} (hμ : orthogonalSupport E μ) :
    ∀ x ∈ supp μ, eval z x = 0 := by
  obtain ⟨K,L,hK,hL,h⟩ := eval_is_block_difference E hz
  intro u hu
  have van (P : Body (k+2)) (hP : P.carrier ⊆ (E : Set _)) : supportFn P u = 0 := by
    obtain ⟨p,hp,e⟩ := exists_supportPoint P u
    exact e.symm.trans ((E.mem_orthogonal _).mp (hμ u hu) p (hP hp))
  rw [h]
  simp [van K hK,van L hL]

/-- Lower-level geometric data for a corner. The two test identities in
`split` are the unchanged radical components and the dimension-vanishing
self-block term. All estimates at the corner are proved below. -/
structure CornerGeometry (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2))
    (D : Refs k) where
  testA : Probe D (blockSpace C a.val) (ballOf C b)
  testB : Probe D (blockSpace C b.val) (ballOf C a)
  primA : ∀ g, Common C a b g → testA.vanish g
  primB : ∀ g, Common C a b g → testB.vanish g
  spanA : orthogonalSupport (blockSpace C a.val) (PartI.area D (ballOf C a))
  spanB : orthogonalSupport (blockSpace C b.val) (PartI.area D (ballOf C b))
  split : ∀ r : Virtual (k+2), exactExpression D (eval r) →
    ∃ (w : unchangedSpace C a b ξ) (u v : Virtual (k+2)),
      u ∈ blockVirtual (blockSpace C a.val) ∧ v ∈ blockVirtual (blockSpace C b.val) ∧
      virtualTrace _ r = w.val + virtualTrace _ u + virtualTrace _ v ∧
      testA.vanish (r-u) ∧ testB.vanish (r-v)

theorem CornerGeometry.correction {C : Refs k} {a b : MaxBlock C} {ξ : Unchanged a b → Area (k+2)}
    {D : Refs k} (H : CornerGeometry C a b ξ D) {g r : Virtual (k+2)} (hg : Common C a b g)
    (hr : exactExpression D (eval r)) {ε : ℝ} (he : absIntegral
      (PartI.area D (ballOf C a + ballOf C b)) (virtualTrace _ (g-r)) ≤ ε) :
    Nonempty (CornerCorrection (virtualTrace _ g) (unchangedSpace C a b ξ) (blockSpace C a.val)
      (blockSpace C b.val) (PartI.area D (ballOf C a)) (PartI.area D (ballOf C b)) ε) := by
  obtain ⟨w,u,v,hu,hv,hr',hua,hvb⟩ := H.split r hr
  have ha := H.testA.compare (z := r-g) hu (by
    intro A hA
    rw [show r-g-u=(r-u)-g by abel,map_sub,LinearMap.sub_apply,hua A hA,H.primA g hg A hA,sub_zero])
  have hb := H.testB.compare (z := r-g) hv (by
    intro A hA
    rw [show r-g-v=(r-v)-g by abel,map_sub,LinearMap.sub_apply,hvb A hA,H.primB g hg A hA,sub_zero])
  obtain ⟨s,hs,hh⟩ := ha
  obtain ⟨t,ht,ht'⟩ := hb
  rw [map_sub,l1_sub_comm _ (virtualTrace _ r) (virtualTrace _ g),hr'] at hh ht'
  rw [map_sub,hr',area_add] at he
  exact ⟨⟨w,virtualTrace _ u,virtualTrace _ v,local_zero hu H.spanA,local_zero hv H.spanB,
    he,⟨s,hs,hh⟩,⟨t,ht,ht'⟩⟩⟩

end AFStability.Gluing
