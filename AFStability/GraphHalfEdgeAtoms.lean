import AFStability.GraphHalfEdgeIndex
import AFStability.GraphArcUnique
import AFStability.GraphTangentIncidence
import AFStability.GraphLocalFromPartI

/-! Translate the geometric outgoing neighbors of a facet into the finite
sum of tangent atoms appearing in the oriented SphericalFan structure. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k m l : ℕ} {R : Body (k+2)}
namespace HalfIndex
variable (V : Fin m ≃ ↥(facetNormals R)) (s d : Fin l → Fin m)
local notation "N" => FanOrientation.indexedNormal V


private theorem outgoing (J : (j : Fin l) → MinorArc (N (s j)) (N (d j))) (i : Fin m) (h : Fin l ⊕ Fin l) (eq : origin s d h=i) :
    ∃ B : MinorArc (N i) (N (target s d h)), B.tangent = FanOrientation.halfTangents V s d J i h := by
  subst i
  cases h with
  | inl j => exact ⟨J j,by simp [FanOrientation.halfTangents,origin]⟩
  | inr j => exact ⟨(J j).reversed,by simp [FanOrientation.halfTangents,origin,MinorArc.reversed]⟩

private theorem target_tangent_eq {n : ℕ} {u p q : Dir n} (B : MinorArc u p) (A : MinorArc u q) (e : p=q) :
    B.tangent = A.tangent := by subst q; exact B.tangent_unique A

private theorem outgoing_matches (J : (j : Fin l) → MinorArc (N (s j)) (N (d j))) {e : Fin l ≃ FanEdge R} (hr : simple R)
    (inc : ∀ j, IncidentPair R (N (s j)) (N (d j))) (en : ∀ j, (e j).val = {N (s j),N (d j)})
    (i : Fin m) (a : TangentDir (N i)) (v : Dir (k+2)) (iv : IncidentPair R (N i) v) (q : MinorArc (N i) v) (qa : q.tangent=a) :
    ∃! h : Fin l ⊕ Fin l, origin s d h=i ∧ FanOrientation.halfTangents V s d J i h=a := by
  obtain ⟨h,hh,uniq⟩ := index_unique N s d e inc en (N i) v iv
  have inj : Function.Injective N := Subtype.val_injective.comp V.injective
  have label : origin s d h=i := inj hh.1
  obtain ⟨B,hB⟩ := outgoing V s d J i h label
  refine ⟨h,⟨label,hB.symm.trans ((target_tangent_eq B q hh.2).trans qa)⟩,?_⟩
  rintro h' ⟨lab,tan⟩
  obtain ⟨B',hB'⟩ := outgoing V s d J i h' lab
  have near : IncidentPair R (N i) (N (target s d h')) := lab ▸ incident N s d inc h'
  have neighbor := neighbor_unique hr near iv B' q (hB'.trans (tan.trans qa.symm))
  exact uniq h' ⟨congrArg N lab,neighbor⟩

private theorem sum_matching {I A : Type*} [Fintype I] [DecidableEq A] (loc : I → A) (active : I → Prop) [DecidablePred active]
    (weight : I → ℝ) (mass : A → ℝ) (atom : ∀ h, active h → mass (loc h) = weight h)
    (a : A) (covers : mass a ≠ 0 → ∃! h, active h ∧ loc h=a) :
    mass a = ∑ h, if loc h=a then (if active h then weight h else 0) else 0 := by
  classical
  by_cases hn : mass a=0
  · rw [hn]
    symm
    apply Finset.sum_eq_zero
    intro h _
    by_cases act : active h
    · by_cases eq : loc h=a
      · rw [if_pos eq,if_pos act,←atom h act,eq,hn]
      · simp [eq]
    · simp [act]
  · obtain ⟨h,⟨act,eq⟩,un⟩ := covers hn
    rw [Finset.sum_eq_single h]
    · rw [if_pos eq,if_pos act,←atom h act,eq]
    · intro z _ ne
      by_cases h₁ : loc z=a
      · have na : ¬active z := fun h₂ => ne (un z ⟨h₂,h₁⟩)
        simp [h₁,na]
      · simp [h₁]
    · simp

theorem indexed_localArea (J : (j : Fin l) → MinorArc (N (s j)) (N (d j))) (hr : simple R) (C : Refs k) (hk : 0 < k) (poly : ∀ i, isPoly (C i))
    (E : Fin l ≃ FanEdge R) (inc : ∀ j, IncidentPair R (N (s j)) (N (d j))) (en : ∀ j, (E j).val = {N (s j),N (d j)})
    (w : Fin l → ℝ) (hw : ∀ j, 0 ≤ w j) (front : ∀ j, secondFaceVolume C (N (s j)) (J j).tangent = w j)
    (back : ∀ j, secondFaceVolume C (N (d j)) (J j).incoming = w j)
    (covered : ∀ i (a : TangentDir (N i)), secondFaceVolume C (N i) a ≠ 0 →
      ∃ v, IncidentPair R (N i) v ∧ ∃ q : MinorArc (N i) v, q.tangent=a) (i : Fin m) :
    TangentAreaRep C (N i) (∑ h : Fin l ⊕ Fin l, ENNReal.ofReal
      (if origin s d h=i then w (underlying h) else 0) • Measure.dirac (FanOrientation.halfTangents V s d J i h)) := by
  classical
  let loc := FanOrientation.halfTangents V s d J i
  have atom (h : Fin l ⊕ Fin l) (eq : origin s d h=i) : secondFaceVolume C (N i) (loc h) = w (underlying h) := by
    subst i
    cases h with
    | inl j => simpa [loc,FanOrientation.halfTangents,origin,underlying] using front j
    | inr j => simpa [loc,FanOrientation.halfTangents,origin,underlying] using back j
  apply localArea_of_incident_volumes C hk poly (N i) loc (fun h => if origin s d h=i then w (underlying h) else 0)
    (fun h => by dsimp only; split <;> first | exact hw _ | exact le_rfl)
  intro a
  rw [←secondFaceVolume_eq_projectedEdgeVolume]
  apply sum_matching loc (fun h => origin s d h=i) (fun h => w (underlying h)) (secondFaceVolume C (N i)) atom a
  intro nz
  obtain ⟨v,pair,q,qa⟩ := covered i a nz
  exact outgoing_matches V s d J hr inc en i a v pair q qa

end HalfIndex
end AFStability.Graph
