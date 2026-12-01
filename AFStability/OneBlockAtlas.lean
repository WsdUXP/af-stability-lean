import AFStability.OneBlockUniform
import AFStability.BlockMeasureSpan

/-! All single-block sample estimates, including the trace selection and
normalization, are derived from the finite measured positive-face atlas. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Gluing AFStability.Quadrature Set MeasureTheory
variable {k d : ℕ}

/-- The geometric data still to construct from the positive mixed faces. -/
structure AtlasFamily (C : Refs k) (a : MaxBlock C) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (ξ : Area d) where
  tracePoints : Finset (Dir (k+2))
  traceSupport : supp (PartI.area C (subspaceBall (blockSpace C a.val))) = tracePoints
  p : ℕ
  fixed : Fin p → C(Dir d,ℝ)
  constants : ChartConstants
  charts : ∀ (A : Body d) (ν : Area d), direction A = ⊤ → IsSurfaceArea A ν → isPoly A →
    (0 : Space d) ∈ A.carrier → SampleData ξ ν → (∀ i, moment ν (fixed i) = moment ξ (fixed i)) →
    ∀ z ∈ repeats C a, (∀ u ∈ tracePoints, eval z u = 0) →
      let T := intrinsicReplacement C a e A
      Nonempty (MeasuredCharts constants (blockSpace C a.val) (PartI.area T (ball _)) z (-form T z z))

theorem commonSelections_of_atlas {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i ∉ a.val, isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d)
    (source : PartI.IsCoordinateArea C a e ξ) (G : AtlasFamily C a e ξ) : CommonSelections C a e ξ := by
  classical
  have hd : 2 ≤ d := by
    have ed : d = blockDim C a := by simpa [Space,blockDim] using e.toLinearEquiv.finrank_eq
    rw [ed];exact PartI.blockDim_ge_two a
  letI : Nonempty (Dir d) := by
    obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
    obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space (j+2))) (r := 1)).mpr zero_le_one
    exact ⟨⟨v,hv⟩⟩
  have span := PartI.intrinsic_area_spanning hc a e source
  have center := PartI.intrinsic_area_centered hc a e source
  obtain ⟨_,_,realize⟩ := bounded_minkowski_realization hd ξ span center
  have existsBody (ν : Area d) : ∃ A : Body d, SampleData ξ ν → direction A = ⊤ ∧ IsSurfaceArea A ν ∧
      isPoly A ∧ (0 : Space d) ∈ A.carrier := by
    by_cases h : SampleData ξ ν
    · obtain ⟨A,hA,hν,hp,h0,_⟩ := realize ν h.2.1 h.2.2 h.1
      exact ⟨A,fun _ => ⟨hA,hν,hp,h0⟩⟩
    · exact ⟨ball _,fun he => (h he).elim⟩
  choose A body using existsBody
  let T (ν : Area d) := intrinsicReplacement C a e (A ν)
  let μ (ν : Area d) := PartI.area (T ν) (ball _)
  let P := repeats C a
  let W := unchangedVirtuals C a
  let u : G.tracePoints → Dir (k+2) := Subtype.val
  let R := restriction u
  have joint (ν : Area d) (h : SampleData ξ ν) : ∃ J : LocalBody C a, T ν = overwriteBlock C a J.val :=
    ⟨⟨embeddedBody e (A ν),embeddedBody_inside e _,embeddedBody_full e _ (body ν h).1⟩,rfl⟩
  have orig (ν : Area d) (h : Eligible ξ G.fixed ν) : SampleData ξ ν := ⟨h.1,h.2.1,h.2.2.1⟩
  choose r hr using fun g : P => critical_pair_density hc a e g.val g.val
  let D (z : P) := -virtualTrace _ (r z)
  have density (ν : Area d) (h : SampleData ξ ν) (z : P) :
      (∫ x, D z x ∂(ν : Measure _)) = -form (T ν) z.val z.val := by
    have hn : PartI.HasBlockMeasure C a e (T ν) ν := .repeated (A ν) (body ν h).1
      (fun i hi => by simp [T,intrinsicReplacement,hi]) (body ν h).2.1
    rw [hr z (T ν) (fun i hi => by simp [T,intrinsicReplacement,hi]) ν hn]
    exact integral_neg _
  have primitive (ν : Area d) (h : SampleData ξ ν) (z : P) : form (T ν) z.val (atom (ball _)) = 0 := by
    obtain ⟨J,eq⟩ := joint ν h
    rw [eq]; exact (z.property J).1
  obtain ⟨_,rule,_⟩ := sphereBarycentricQuadrature ξ center span
  have sample : ∀ q : SampleSpace ξ, Nonempty (PolytopalTraceSample u (ruleMeasure ξ.mass q.val) P W D) := by
    intro q
    let ν := ruleMeasure ξ.mass q.val
    have data : SampleData ξ ν := ⟨(rule q).2.1,NNReal.eq (by
      change ((ν : Measure (Dir d)) univ).toReal = _
      rw [(rule q).1,ENNReal.coe_toReal]),(rule q).2.2.2.2⟩
    let J : LocalBody C a := ⟨embeddedBody e (A ν),embeddedBody_inside e _,embeddedBody_full e _ (body _ data).1⟩
    have eq : T ν = overwriteBlock C a J.val := rfl
    let b := replaceLabel hc a J a
    let E := blockSpace C a.val
    let η := PartI.area C (subspaceBall E)
    have hη : PartI.area (T ν) (subspaceBall E) = η :=
      repeated_area_eq e source (A ν) (body _ data).1 (body _ data).2.1 data.2.1
    have hsupp : (η : Measure _).support = range u := by
      change supp (PartI.area C (subspaceBall E)) = range (Subtype.val : ↥G.tracePoints → Dir (k+2))
      rw [G.traceSupport]; ext x; simp
    refine ⟨⟨T ν,label_critical hc a J,?_,b,⟨subspaceBall E,fun _ h => h.1⟩,η,
      hη ▸ PartI.area_spec (T ν) (subspaceBall E),hsupp,?_,(unchanged_under_replacement hc a J).le,
      primitive ν data,density ν data⟩⟩
    · intro i
      by_cases hi : i ∈ a.val
      · simpa [T,intrinsicReplacement,hi] using embeddedBody_poly e _ (body ν data).2.2.1
      · simpa [T,intrinsicReplacement,hi] using poly i hi
    · intro i
      rw [show blockSpace (T ν) b.val = E from label_space hc a J a,←block_measure_span hc a]
      refine Submodule.subset_span ⟨u i,?_,rfl⟩
      change u i ∈ (η : Measure _).support
      rw [hsupp]; exact mem_range_self i
  obtain ⟨snon,stest⟩ := criticalTraceSampleInputs ξ u P W D sample
  have bounds (x y : Virtual (k+2)) : ∃ N : ℝ, ∀ ν, Eligible ξ G.fixed ν → |form (T ν) x y| ≤ N := by
    obtain ⟨N,hN⟩ := fixed_mass_pair_bound hc a e ξ x y
    exact ⟨N,fun ν h => hN (A ν) ν (body ν (orig ν h)).1 (body ν (orig ν h)).2.1 h.2.1⟩
  obtain ⟨M,hM⟩ := bounds (atom (ball _)) (atom (ball _))
  let N := ((k+2 : ℕ) : ℝ) * max M 0
  have n0 : 0 ≤ N := mul_nonneg (by positivity) (le_max_right _ _)
  have mass (ν : Area d) (h : Eligible ξ G.fixed ν) : (μ ν : Measure (Dir (k+2))).real univ ≤ N := by
    rw [area_mass (PartI.area_spec (T ν) (ball _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hi : mv (T ν) (ball _) (ball _) ≤ M := by simpa only [form_atom] using (le_abs_self _).trans (hM ν h)
    exact hi.trans (le_max_left _ _)
  obtain ⟨K,hK,hs⟩ := criticalPolytopes_of_measuredCharts ξ G.fixed T μ P W R (unchanged_le_repeats hc a)
    G.constants (PartI.minkowski_intrinsic d hd) D snon stest (fun ν h => density ν (orig ν h))
    (fun ν h w hw => by
      obtain ⟨J,eq⟩ := joint ν (orig ν h)
      rw [eq];exact unchanged_radical a _ (fun b hb => unchanged_outside hc a b hb J) hw)
    (fun ν h g hg => by
      obtain ⟨J,eq⟩ := joint ν (orig ν h)
      exact PartI.primitive _ (PartI.ball_positive _ (eq ▸ label_critical hc a J)) g (primitive ν (orig ν h) ⟨g,hg⟩))
    bounds n0 mass (fun s => Submodule.subset_span (Or.inl ⟨s,rfl⟩)) (fun ν h => by
      let J : LocalBody C a := ⟨embeddedBody e (A ν),embeddedBody_inside e _,embeddedBody_full e _ (body ν (orig ν h)).1⟩
      let b := replaceLabel hc a J a
      have hh : blockSpace (T ν) b.val = blockSpace C a.val := label_space hc a J a
      let e' : Space d ≃ₗᵢ[ℝ] blockSpace (T ν) b.val := hh.symm ▸ e
      have crit : Critical (T ν) := label_critical hc a J
      obtain ⟨H⟩ := PartI.mixed_area_duality_family crit b e' (ball _)
      have hμ : H.S = μ ν := isArea_unique H.original (PartI.area_spec _ _)
      refine ⟨b,e',H,hμ,fun z hz hR => ⟨?_,?_⟩⟩
      · intro Y full
        let L : LocalBody C a := ⟨embeddedBody e' Y,(fun x hx => hh.le (embeddedBody_inside e' Y hx)),(embeddedBody_full e' Y full).trans hh⟩
        have eq : intrinsicReplacement (T ν) b e' Y = overwriteBlock C a L.val := by
          funext i; by_cases hi : i ∈ a.val <;> simp [intrinsicReplacement,T,b,label_val,overwriteBlock,hi,L]
        rw [eq];exact (hz L).1
      · rw [hh,hμ]
        exact G.charts (A ν) ν (body ν (orig ν h)).1 (body ν (orig ν h)).2.1 (body ν (orig ν h)).2.2.1
          (body ν (orig ν h)).2.2.2 (orig ν h) h.2.2.2 z hz (fun u' hu => congrFun hR ⟨u',hu⟩))
  refine ⟨K,hK,fun m f => ?_⟩
  obtain ⟨ν,h,hm,hg⟩ := hs m f
  obtain ⟨full,surf,hpoly,h0⟩ := body ν (orig ν h)
  exact ⟨A ν,ν,full,surf,hpoly,h0,orig ν h,hm,hg⟩

theorem lemmaOneEight_of_atlas {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i ∉ a.val, isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d)
    (source : PartI.IsCoordinateArea C a e ξ) (G : AtlasFamily C a e ξ) : SelectedPolytopes C a e ξ :=
  selectedPolytopes_of_commonEstimates hc a e ξ source (commonSelections_of_atlas hc a poly e ξ source G)

end AFStability.OneBlock
