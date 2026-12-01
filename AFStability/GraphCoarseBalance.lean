import AFStability.GraphNetworkConnectivity
import AFStability.GraphSphericalOperator
import AFPart2.AreaCentering

/-! Kirchhoff balance at every endpoint of a finite spherical graph that
realizes the global mixed-volume pairing. A virtual polytope interpolates
the indicator of the chosen vertex among the finitely many endpoints. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2 AFPart2.Geometry Set MeasureTheory
open scoped Classical
variable {n k : ℕ} {I : Type*}

def velocity (A : Directions n I) (e : I) (t : ℝ) :=
  -Real.sin t • A.start e + Real.cos t • A.tangent e

def endpointFlux (A : Directions n I) (u : Dir n) (e : I) :=
  (if A.unitArc e 0 = u then A.weight e • A.tangent e else 0) -
    (if A.unitArc e (A.len e) = u then A.weight e • A.velocity e (A.len e) else 0)

private theorem translation_pairing (A : Directions n I) (x : Space n) (f : Virtual n) (e : I) :
    (let z := fun t => homogeneousEval f (A.arc e t)
     let y := fun t => homogeneousEval (atom (pointBody x)) (A.arc e t)
     ∫ t in (0:ℝ)..A.len e, z t * y t - deriv z t * deriv y t) =
       eval f (A.unitArc e 0) * inner ℝ x (A.tangent e) -
       eval f (A.unitArc e (A.len e)) * inner ℝ x (A.velocity e (A.len e)) := by
  let a := inner ℝ x (A.start e)
  let b := inner ℝ x (A.tangent e)
  have hy : (fun t => homogeneousEval (atom (pointBody x)) (A.arc e t)) = harmonic a b := by
    funext t
    rw [show homogeneousEval _ (A.arc e t) = _ from homogeneousEval_dir _ (A.unitArc e t),eval_atom,supportFn_pointBody]
    simp only [linearFn,unitArc,arc,circle,inner_add_right,real_inner_smul_right,harmonic,a,b];ring
  have hb (t) : harmonicVel a b t = inner ℝ x (A.velocity e t) := by
    simp only [harmonicVel,velocity,inner_add_right,real_inner_smul_right,a,b];ring
  obtain ⟨K,hl⟩ := virtual_circle_lipschitz f (A.start e) (A.tangent e)
  dsimp only
  simp only [congrFun hy,fun t => (hasDerivAt_harmonic a b t).deriv]
  apply Eq.trans (harmonic_arc_pairing (z:=fun t => homogeneousEval f (A.arc e t)) a b 0 (A.len e) hl)
  rw [hb,hb,show A.velocity e 0 = A.tangent e by simp [velocity]]
  dsimp only
  rw [show homogeneousEval f (A.arc e 0) = _ from homogeneousEval_dir f (A.unitArc e 0),
    show homogeneousEval f (A.arc e (A.len e)) = _ from homogeneousEval_dir f (A.unitArc e (A.len e))]

theorem endpoint_centered [Fintype I] (A : Directions (k+2) I) (T : Refs k) (realized : A.PolyhedralRefinements T)
    (u : Dir (k+2)) : ∑ e, A.endpointFlux u e = 0 := by
  classical
  let endpoints := (Finset.univ.image (fun e => A.unitArc e 0)) ∪
    (Finset.univ.image (fun e => A.unitArc e (A.len e)))
  let value (v : Dir (k+2)) : ℝ := if v=u then 1 else 0
  obtain ⟨f,_,hf⟩ := finiteFacetInterpolation (E:=⊤) endpoints (fun _ _ => trivial) value
  have l (e) : eval f (A.unitArc e 0) = value (A.unitArc e 0) :=
    hf _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have r (e) : eval f (A.unitArc e (A.len e)) = value (A.unitArc e (A.len e)) :=
    hf _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  apply ext_inner_left ℝ
  intro x
  have hz : inRadical (form T) (atom (pointBody x)) := by
    apply radical_of_tests
    intro X
    have h := area_centered_point T X _ (PartI.area_spec T X) x
    rw [←supportFn_pointBody,PartI.area_spec T X] at h
    simpa using (mul_eq_zero.mp h).resolve_left (by positivity)
  have h := A.mixedVolume_pairing T realized (PartI.exists_area T) f (atom (pointBody x))
  rw [form_symm,hz,mul_zero,mul_zero] at h
  rw [inner_sum,inner_zero_right]
  apply Eq.trans _ h.symm
  apply Finset.sum_congr rfl
  intro e _
  rw [A.translation_pairing x f e,l,r]
  by_cases hs : A.unitArc e 0 = u <;> by_cases he : A.unitArc e (A.len e) = u <;>
    simp [endpointFlux,value,hs,he,inner_sub_right,real_inner_smul_right,mul_sub]

end AFStability.Graph.Directions
