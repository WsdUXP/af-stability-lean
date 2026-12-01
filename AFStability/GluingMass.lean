import AFStability.BlockProjection
import AFStability.GluingFamily

noncomputable section
namespace AFStability.Gluing
open AFPart2 AFPart2.Geometry
variable {k : ℕ}

private theorem area_same_on {C D : Refs k} {s : Finset (Fin k)} {E : Submodule ℝ (Space (k+2))}
    {μ : Area (k+2)} (h : ∀ i ∈ s, C i = D i) (hμ : IsIntrinsicArea C s E μ) :
    IsIntrinsicArea D s E μ := by
  refine ⟨hμ.1,fun K hK => ?_⟩
  rw [←intrinsicFor_congr h E K]
  exact hμ.2 K hK

/-- All four common-edge identities used by the three-corner gluing
argument. The two samples only have to preserve their own intrinsic mass. -/
theorem corner_area_identities {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : PolytopalLaw C a Ω) (Q : PolytopalLaw C b Λ) (x : Ω) (y : Λ) :
    let A := P.body x
    let B := Q.body y
    PartI.area (firstTuple C a b A) (ballOf C a) = PartI.area C (ballOf C a) ∧
    PartI.area (secondTuple C a b B) (ballOf C b) = PartI.area C (ballOf C b) ∧
    PartI.area (bothTuple C a b A B) (ballOf C a) = PartI.area (secondTuple C a b B) (ballOf C a) ∧
    PartI.area (bothTuple C a b A B) (ballOf C b) = PartI.area (firstTuple C a b A) (ballOf C b) := by
  dsimp only
  let A := P.body x
  let B := Q.body y
  let D := overwriteBlock C a A.val
  let F := overwriteBlock C b B.val
  let G := overwriteBlock D b B.val
  have ha (i : Fin k) (hi : i ∈ a.val) : i ∉ b.val := fun hj => hab (maxBlock_eq_of_common_index hc a b hi hj)
  have hb (i : Fin k) (hi : i ∈ b.val) : i ∉ a.val := fun hj => ha i hj hi
  have src (s : MaxBlock C) (i : Fin k) (hi : i ∈ s.val) :
      direction (C i) ≤ blockSpace C s.val := le_iSup₂_of_le i hi le_rfl
  have hD (i) (hi : i ∈ a.val) : direction (D i) ≤ blockSpace C a.val := by simp [D,overwriteBlock,hi,A.property.2]
  have hF (i) (hi : i ∈ b.val) : direction (F i) ≤ blockSpace C b.val := by simp [F,overwriteBlock,hi,B.property.2]
  have hGA (i) (hi : i ∈ a.val) : D i = G i := by simp [G,overwriteBlock,ha i hi]
  have hGB (i) (hi : i ∈ b.val) : F i = G i := by simp [G,F,overwriteBlock,hi]
  have hFA (i) (hi : i ∈ a.val) : C i = F i := by simp [F,overwriteBlock,ha i hi]
  have hDB (i) (hi : i ∈ b.val) : C i = D i := by simp [D,overwriteBlock,hb i hi]
  refine ⟨?_,?_,?_,?_⟩
  · exact area_blockBall_eq_of_mass (C:=D) (D:=C) a.val _ a.property.1.2 hD (src a)
      (fun i hi => by simp [D,overwriteBlock,hi]) (P.sampledArea x) P.originalArea (P.sampledMass x)
  · exact area_blockBall_eq_of_mass (C:=F) (D:=C) b.val _ b.property.1.2 hF (src b)
      (fun i hi => by simp [F,overwriteBlock,hi]) (Q.sampledArea y) Q.originalArea (Q.sampledMass y)
  · exact area_blockBall_eq_of_mass (C:=G) (D:=F) a.val _ a.property.1.2 (fun i hi => hGA i hi ▸ hD i hi)
      (fun i hi => hFA i hi ▸ src a i hi)
      (fun i hi => by simp [G,F,D,overwriteBlock,hi]) (area_same_on hGA (P.sampledArea x))
      (area_same_on hFA P.originalArea) (P.sampledMass x)
  · exact area_blockBall_eq_of_mass (C:=G) (D:=D) b.val _ b.property.1.2 (fun i hi => hGB i hi ▸ hF i hi)
      (fun i hi => hDB i hi ▸ src b i hi)
      (fun i hi => by simp [G,overwriteBlock,hi]) (area_same_on hGB (Q.sampledArea y))
      (area_same_on hDB Q.originalArea) (Q.sampledMass y)

end AFStability.Gluing
