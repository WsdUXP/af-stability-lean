import AFStability.OneBlockVariation
import AFStability.RegularRefinement
import AFStability.GluingGeometry

/-! Finiteness of the actual transverse measure, even though its testing
body is a subspace ball and the exceptional block may be nonpolytopal. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Gluing Set MeasureTheory
variable {k : ℕ}

theorem finite_polytopal_area {D : Refs k} (poly : ∀ i, isPoly (D i))
    (P : Body (k+2)) (hP : isPoly P) (h0 : (0 : Space _) ∈ P.carrier) :
    (supp (PartI.area D P)).Finite := by
  obtain ⟨R,hs,_,_,href⟩ := Quantitative.finiteRefinement (regular_refinements _) D poly
  let Q := R+P
  have full : direction Q = ⊤ := by
    apply top_unique
    rw [←hs.2.1]
    exact direction_mono (K:=R) (L:=Q) fun x hx => ⟨x,hx,0,h0,by simp⟩
  have hp := poly_add hs.1 hP
  have s := PartI.support_of_compatible D Q hp full (fun i => refines_trans (sum_refines_left R P) (href i))
  have sub : supp (PartI.area D P) ⊆ supp (PartI.area D Q) := by
    rw [show Q = R+P from rfl,area_add]
    change _ ⊆ ((PartI.area D R+PartI.area D P : Area (k+2)) : Measure (Dir (k+2))).support
    rw [FiniteMeasure.toMeasure_add,Measure.support_add]
    exact subset_union_right
  exact (Polar.finite_facetNormals Q hp full).subset (sub.trans s)

theorem finite_transverse_support {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i ∉ a.val, isPoly (C i)) :
    (supp (PartI.area C (subspaceBall (blockSpace C a.val)))).Finite := by
  let E := blockSpace C a.val
  let F := subspaceBall E
  let B := ball (k+2)
  obtain ⟨A,hA,h0,hle,dir,_⟩ := innerPolytopeApproximation F
    (show (0 : Space _) ∈ F.carrier from ⟨Metric.mem_closedBall_self zero_le_one,E.zero_mem⟩)
  have full : direction A = E := dir.trans (direction_subspaceBall E)
  let J : LocalBody C a := ⟨A,fun _ h => (hle h).2,full⟩
  let D := overwriteBlock C a A
  have hp : ∀ i, isPoly (D i) := by
    intro i; by_cases h : i ∈ a.val <;> simp [D,overwriteBlock,h,hA,poly i]
  have locC (i) (hi : i ∈ a.val) : direction (C i) ≤ E := le_iSup₂_of_le i hi le_rfl
  have locD (i) (hi : i ∈ a.val) : direction (D i) ≤ E := by simp [D,overwriteBlock,hi,full]
  have out (i) (hi : i ∉ a.val) : C i = D i := by simp [D,overwriteBlock,hi]
  have posC : 0 < mv C F B := by
    simpa [criticalBall,F,E,B] using
      (blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  have posD : 0 < mv D A B := by
    apply (PartI.dimension_criterion k D A B).2.mpr
    rw [dir]
    apply (PartI.dimension_criterion k D F B).2.mp
    have geom := overwrite_geometry hc (D:=C) (fun _ => le_rfl) (fun _ => rfl) a full
    simpa [D,F,B,E,criticalBall] using (blockBall_tests_of_spaces hc (PartI.dimension_criterion _) geom.1 geom.2).2.2 a
  let p := intrinsicFor D a.val E A
  let q := intrinsicFor C a.val E F
  have pn : p ≠ 0 := by
    intro hz
    have h := PartI.saturated_projection D a.val E a.property.1.2 locD A B J.property.1
    change intrinsicFor D a.val E A = 0 at hz
    rw [hz,zero_mul,zero_div] at h
    exact posD.ne' h
  have scale (X : Body (k+2)) : mv C X F = (q/p)*mv D X A := by
    rw [mv_symm C X F,mv_symm D X A,PartI.saturated_projection C a.val E a.property.1.2 locC F X (fun _ h => h.2),
      PartI.saturated_projection D a.val E a.property.1.2 locD A X J.property.1,complementVolume_congr E out X]
    change q*_/_ = (q/p)*(p*_/ _)
    field_simp
  have hr : 0 ≤ q/p := by
    have h := scale B
    rw [mv_symm C B F,mv_symm D B A] at h
    exact nonneg_of_mul_nonneg_left (h ▸ posC.le) posD
  let t := (q/p).toNNReal
  have ht : (t : ℝ) = q/p := Real.coe_toNNReal _ hr
  have area : IsArea C F (t • PartI.area D A) := by
    intro X
    rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,PartI.area_spec D A X,scale X,NNReal.smul_def,ht,smul_eq_mul]
    ring
  have eq := isArea_unique (PartI.area_spec C F) area
  rw [eq]
  apply (finite_polytopal_area hp A hA h0).subset
  change ((t • PartI.area D A : Area _) : Measure (Dir (k+2))).support ⊆ (PartI.area D A : Measure (Dir (k+2))).support
  rw [FiniteMeasure.toMeasure_smul]
  exact Measure.smul_absolutelyContinuous.support_mono
end AFStability.OneBlock
