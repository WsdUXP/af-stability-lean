import AFStability.GraphWeightedSubdivision
import AFStability.GraphMeasuredArcs

/-! The canonical minor arc and two-dimensional plane of an oriented
weighted geodesic edge given by its initial unit position and velocity. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ} {ι : Type*} (A : Directions n ι)

def sourceDir (i : ι) : Dir n := ⟨A.start i,by simpa using A.unitStart i⟩
def targetDir (i : ι) : Dir n := A.unitArc i (A.len i)
def sourceTangent (i : ι) : TangentDir (A.sourceDir i) :=
  ⟨⟨A.tangent i,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (A.orthogonal i)⟩,
    by simpa [Metric.mem_sphere] using A.unitTangent i⟩

def minor (i : ι) (short : A.len i < Real.pi) : MinorArc (A.sourceDir i) (A.targetDir i) := by
  let L := A.len i
  let u := A.start i
  let a := A.tangent i
  let b := Real.sin L • u - Real.cos L • a
  have uu : inner ℝ u u=1 := by rw [real_inner_self_eq_norm_sq,A.unitStart];norm_num
  have aa : inner ℝ a a=1 := by rw [real_inner_self_eq_norm_sq,A.unitTangent];norm_num
  have ua : inner ℝ u a=0 := A.orthogonal i
  have au : inner ℝ a u=0 := (real_inner_comm _ _).trans ua
  have bo : inner ℝ (circle u a L) b=0 := by
    simp only [circle,b,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,uu,aa,ua,au]
    ring
  have bn : ‖b‖=1 := by
    have e := norm_sub_sq_real (Real.sin L • u) (Real.cos L • a)
    change ‖b‖^2 = _ at e
    simp only [norm_smul,Real.norm_eq_abs,show ‖u‖=1 from A.unitStart i,show ‖a‖=1 from A.unitTangent i,
      mul_one,sq_abs,real_inner_smul_left,real_inner_smul_right,ua,mul_zero,sub_zero] at e
    nlinarith [Real.sin_sq_add_cos_sq L,norm_nonneg b]
  exact ⟨L,A.lengthPos i,short,A.sourceTangent i,
    ⟨⟨b,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr bo⟩,by simpa [Metric.mem_sphere] using bn⟩,rfl,rfl⟩

end AFStability.Graph.Directions
