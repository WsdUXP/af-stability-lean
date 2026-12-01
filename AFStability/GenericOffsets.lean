import AFStability.PolytopeGeometry
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Generic facet offsets preserve old face incidences under sufficiently
small inward perturbations. No normal-fan theorem is used. -/
noncomputable section
namespace AFStability
open AFPart2.Geometry Set Topology Filter
variable {n : ℕ} {ι : Type*} [Fintype ι]

private def rowMap (u : ι → Dir n) (s : Finset ι) : Space n →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun i => (innerSL ℝ (u i : Space n)).toLinearMap

private def restriction (s : Finset ι) : (ι → ℝ) →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj i.val

private theorem generic_rows (u : ι → Dir n) :
    Dense {b : ι → ℝ | ∀ x : Space n,
      (Finset.univ.filter fun i => inner ℝ (u i : Space n) x = b i).card ≤ n} := by
  classical
  let I := {s : Finset ι // n < s.card}
  let bad (s : I) := (LinearMap.range (rowMap u s.val)).comap (restriction s.val)
  have proper (s : I) : bad s ≠ ⊤ := by
    intro ht
    have surj : Function.Surjective (rowMap u s.val) := by
      intro z
      let w (i : ι) := if hi : i ∈ s.val then z ⟨i,hi⟩ else 0
      have hw : w ∈ bad s := ht ▸ Submodule.mem_top
      obtain ⟨x,hx⟩ := hw
      exact ⟨x,hx.trans (funext fun i => by simp [restriction,w,i.property])⟩
    have hh := LinearMap.finrank_le_finrank_of_surjective surj
    simp at hh
    exact (Nat.not_lt_of_ge hh) s.property
  have dense (s : I) : Dense ((bad s : Set (ι → ℝ))ᶜ) := by
    rw [dense_iff_closure_eq,closure_compl]
    have hi : interior (bad s : Set (ι → ℝ)) = ∅ := by
      by_contra h
      exact proper s ((bad s).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))
    simp [hi]
  apply (dense_iInter_of_isOpen (fun s => (bad s).closed_of_finiteDimensional.isOpen_compl) dense).mono
  intro b hb x
  by_contra! h
  let s := Finset.univ.filter fun i => inner ℝ (u i : Space n) x = b i
  have hh := Set.mem_iInter.mp hb (⟨s,h⟩ : I)
  apply hh
  refine ⟨x,?_⟩
  ext i
  exact (Finset.mem_filter.mp i.property).2

/-- All feasible sets of active rows for b have a common supporting point
in the old body, and no point has more than n active rows. The strict
bounds on b put the new polytope inside W with zero in its interior. -/
theorem perturb_offsets (W : Body n) (u : ι → Dir n) (h : ι → ℝ)
    (pos : ∀ i, 0 < h i) :
    ∃ b : ι → ℝ, (∀ i, 0 < b i ∧ b i < h i) ∧
      (∀ x : Space n, (Finset.univ.filter fun i => inner ℝ (u i : Space n) x = b i).card ≤ n) ∧
      ∀ x ∈ W.carrier, ∃ y ∈ W.carrier, ∀ i,
        inner ℝ (u i : Space n) x = b i → inner ℝ (u i : Space n) y = h i := by
  classical
  let I := {s : Finset ι // ¬ ∃ y ∈ W.carrier, ∀ i ∈ s, inner ℝ (u i : Space n) y = h i}
  let candidates (s : I) := rowMap u s.val '' W.carrier
  let G := ⋂ s : I, (restriction s.val) ⁻¹' (candidates s)ᶜ
  have hG : IsOpen G := isOpen_iInter_of_finite (fun s =>
    ((W.isCompact'.image (rowMap u s.val).continuous_of_finiteDimensional).isClosed.isOpen_compl).preimage
      (restriction s.val).continuous_of_finiteDimensional)
  have hm : h ∈ G := by
    apply Set.mem_iInter.mpr
    intro s hh
    obtain ⟨y,hy,he⟩ := hh
    exact s.property ⟨y,hy,fun i hi => congrFun he ⟨i,hi⟩⟩
  let box := {b : ι → ℝ | ∀ i, 0 < b i ∧ b i < h i}
  have boxOpen : IsOpen box := by
    have eq : box = ⋂ i, (fun b : ι → ℝ => b i) ⁻¹' Set.Ioo 0 (h i) := by ext b; simp [box]
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have near : Tendsto (fun t : ℝ => fun i => t * h i) (𝓝 1) (𝓝 h) := by
    simpa using (continuous_pi (fun i => continuous_id.mul continuous_const) :
      Continuous (fun t : ℝ => fun i => t * h i)).tendsto (1 : ℝ)
  have evt : ∀ᶠ t : ℝ in 𝓝 1, (fun i => t*h i) ∈ G := near (hG.mem_nhds hm)
  have evt' := (evt.filter_mono (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).and
    ((eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,⟨htG,ht0⟩,ht1⟩ := (evt'.and self_mem_nhdsWithin).exists
  have hbox : (fun i => t*h i) ∈ box :=
    fun i => ⟨mul_pos ht0 (pos i), by simpa using (mul_lt_mul_of_pos_right ht1 (pos i))⟩
  obtain ⟨b,hb,hbG,hbb⟩ := (generic_rows u).exists_mem_open (hG.inter boxOpen) ⟨_,htG,hbox⟩
  refine ⟨b,hbb,hb,fun x hx => ?_⟩
  let s := Finset.univ.filter fun i => inner ℝ (u i : Space n) x = b i
  by_contra! hno
  have hbad : ¬ ∃ y ∈ W.carrier, ∀ i ∈ s, inner ℝ (u i : Space n) y = h i := by
    rintro ⟨y,hy,hey⟩
    obtain ⟨i,hi,hne⟩ := hno y hy
    exact hne (hey i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  have miss := Set.mem_iInter.mp hbG (⟨s,hbad⟩ : I)
  exact miss ⟨x,hx,funext fun i => (Finset.mem_filter.mp i.property).2⟩

end AFStability
