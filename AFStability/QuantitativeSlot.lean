import AFPart2.FaceTransition
import AFPart2.UniformVolumes

/-! The quantitative, one-reference-slot comparison in equality Lemma 7.6.
The constant is explicit and uses only the mixed volumes of genuine bodies. -/
noncomputable section
namespace AFStability.Quantitative
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages MeasureTheory
variable {k : ℕ}

def absMass (μ : Area (k+2)) (f : Virtual (k+2)) : ℝ :=
  ∫ u, |eval f u| ∂(μ : Measure (Dir (k+2)))

theorem absMass_nonneg (μ : Area (k+2)) (f : Virtual (k+2)) : 0 ≤ absMass μ f :=
  integral_nonneg fun _ => abs_nonneg _

/-- Starting with the absolute-value locality identity, scalar AF controls a
second integral. The square-root term uses the energy of the original input. -/
theorem absMass_compare (C : Refs k) (T X : Body (k+2))
    (μT μX : Area (k+2)) (hT : IsArea C T μT) (hX : IsArea C X μX)
    (loc : DisjointLocality C) (desc : ∀ z, eval z = 0 → inRadical (form C) z)
    (haf : Stability.PrimitiveAF (form C) (atom T))
    (ht : 0 < mv C T T) (hxt : 0 ≤ mv C X T) (hxx : 0 ≤ mv C X X)
    (g : Virtual (k+2)) :
    absMass μX g ≤ 2 * mv C X T / min 1 (mv C T T) *
      (absMass μT g + (k+2 : ℕ) * Real.sqrt |form C g g|) := by
  obtain ⟨v,hv,he⟩ := virtual_abs_self C loc desc g
  have mass (Y : Body (k+2)) (μ : Area (k+2)) (h : IsArea C Y μ) :
      absMass μ g = ((k+2 : ℕ) : ℝ) * form C v (atom Y) := by
    simpa only [absMass, hv] using virtual_area_representation C Y μ h v
  have hn : (0 : ℝ) < (k+2 : ℕ) := by positivity
  have ht0 : 0 ≤ form C v (atom T) :=
    nonneg_of_mul_nonneg_right ((mass T μT hT).symm ▸ absMass_nonneg μT g) hn
  have hh := af_estimate_mixedVolume C T X v (form_symm C) ht haf hxt hxx
  rw [abs_of_nonneg ht0,he] at hh
  rw [mass X μX hX,mass T μT hT]
  calc
    _ ≤ ((k+2 : ℕ) : ℝ) * (2 * mv C X T / min 1 (mv C T T) *
        (form C v (atom T) + Real.sqrt |form C g g|)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hn.le
    _ = _ := by ring

/-- Equality Lemma 7.6. Swapping the body at slot i identifies the
reference integral exactly, also when the bodies or measures are singular. -/
theorem slot_change (D : Refs k) (i : Fin k) (R X : Body (k+2))
    (ν μ : Area (k+2)) (hν : IsArea D R ν)
    (hμ : IsArea (Function.update D i R) X μ)
    (loc : DisjointLocality (Function.update D i R))
    (desc : ∀ z, eval z = 0 → inRadical (form (Function.update D i R)) z)
    (haf : Stability.PrimitiveAF (form (Function.update D i R)) (atom (D i)))
    (htt : 0 < mv (Function.update D i R) (D i) (D i))
    (hxt : 0 ≤ mv (Function.update D i R) X (D i))
    (hxx : 0 ≤ mv (Function.update D i R) X X)
    (g : Virtual (k+2)) :
    let C := Function.update D i R
    absMass μ g ≤ 2 * mv C X (D i) / min 1 (mv C (D i) (D i)) *
      (absMass ν g + (k+2 : ℕ) * Real.sqrt |form C g g|) := by
  have hs : IsArea (Function.update D i R) (D i) ν := by
    intro K
    rw [hν K, mv_symm D K R, mv_exchange_ref D R K i, mv_symm]
  exact absMass_compare _ _ _ ν μ hs hμ loc desc haf htt hxt hxx g

end AFStability.Quantitative
