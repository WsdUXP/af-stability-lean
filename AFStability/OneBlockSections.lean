import AFStability.IntrinsicPartI
import AFStability.TracePolytopal

/-! Simultaneous finite-dimensional representatives of the unchanged critical
blocks in the final passage of the one-block estimate. -/
noncomputable section
open AFPart2 AFPart2.Geometry Set MeasureTheory
namespace AFStability.OneBlock
variable {k : ℕ}

private theorem polytopalFacetData {C : Refs k} (hc : Critical C) (b : MaxBlock C)
    (hp : ∀ i ∈ b.val, isPoly (C i)) : Nonempty (IntrinsicFacetData C b) := by
  let e := intrinsicCoordinates C b
  obtain ⟨ξ,hi⟩ := PartI.intrinsic_area_exists C hc b e
  obtain ⟨μ,hμ,hf⟩ := PartI.coordinate_area_ambient b e hi (PartI.intrinsic_area_finite_of_polytopes b e hi hp)
  exact exists_intrinsicFacetData_of_finite_support hc b μ hμ hf (PartI.unchanged_projection hc)

/-- The weighted intrinsic facet sum detects equality of intrinsic volumes
of the positive and negative bodies of a local representative. -/
private theorem degenerate_of_facet_values {C : Refs k} (b : MaxBlock C) (F : IntrinsicFacetData C b)
    {χ : Sph k} (hχ : Degenerate C b χ) {w : Virtual (k+2)}
    (hw : w ∈ blockVirtual (blockSpace C b.val)) (he : ∀ i : F.faces, eval w i.val = χ i.val) :
    Degenerate C b (eval w) := by
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := eval_is_block_difference _ hw
  obtain ⟨A,B,hA,hB,hm,hAB⟩ := hχ
  let d : ℝ := Module.finrank ℝ (blockSpace C b.val)
  have hd : d ≠ 0 := by dsimp [d]; rw [b.property.1.2]; positivity
  have weights (K L : Body (k+2)) (hK : K.carrier ⊆ blockSpace C b.val) (hL : L.carrier ⊆ blockSpace C b.val) :
      ∑ i : F.faces, F.weights i * (supportFn K i.val - supportFn L i.val) =
        d*(intrinsic C b K - intrinsic C b L) := by
    simp only [mul_sub,Finset.sum_sub_distrib,F.formula K hK,F.formula L hL,d]
  have same : d * (intrinsic C b P - intrinsic C b Q) = d * (intrinsic C b A - intrinsic C b B) := by
    rw [←weights P Q hP hQ,←weights A B hA hB]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (F.weights i * ·) (by simpa only [hPQ,hAB,Pi.sub_apply] using he i)
  rw [hm,sub_self,mul_zero] at same
  exact ⟨P,Q,hP,hQ,sub_eq_zero.mp ((mul_eq_zero.mp same).resolve_left hd),hPQ⟩

private theorem same_trace_of_facet_values {C : Refs k} (hc : Critical C) (b : MaxBlock C)
    (F : IntrinsicFacetData C b) {w z : Virtual (k+2)}
    (hw : w ∈ blockVirtual (blockSpace C b.val)) (hz : z ∈ blockVirtual (blockSpace C b.val))
    (hmatch : ∀ i : F.faces, eval w i.val = eval z i.val) (D : Refs k) (fixed : ∀ i ∈ b.val, D i = C i) :
    ∀ u ∈ supp (PartI.area D (ball _)), eval w u = eval z u := by
  let d : ℝ := Module.finrank ℝ (blockSpace C b.val)
  have hd : d ≠ 0 := by dsimp [d]; rw [b.property.1.2]; positivity
  obtain ⟨t,ht⟩ := PartI.unchanged_projection hc D b fixed
  let μ := PartI.area D (ball _)
  have hμ := PartI.area_spec D (ball _)
  have zero := blockTrace_of_facet_projection F.faces F.weights μ ((k+2 : ℕ)*t/d) (E:=blockSpace C b.val)
    (fun K hK => by
      rw [hμ K,ht K hK,F.formula K hK]
      change _ = _ / d * (d * _)
      field_simp) (Submodule.sub_mem _ hw hz) (fun i => by simp [hmatch i])
  exact fun u hu => sub_eq_zero.mp (by simpa only [map_sub,Pi.sub_apply] using zero u hu)

/-- Every degenerate trace from an unchanged polytopal block has a single
representative in W that works on the area supports of all allowed tuples.
The trace of W is finite-dimensional, even though its virtual bodies include
all the formal atoms of translated points. -/
theorem finite_unchanged_sections (C : Refs k) (hc : Critical C) (a : MaxBlock C)
    (hp : ∀ b : MaxBlock C, b ≠ a → ∀ i ∈ b.val, isPoly (C i)) :
    ∃ W : Submodule ℝ (Virtual (k+2)), W ≤ unchangedVirtuals C a ∧
      FiniteDimensional ℝ (W.map (virtualTrace _)) ∧ (∀ s, atom (pointBody s) ∈ W) ∧
      ∀ b : MaxBlock C, b ≠ a → ∀ χ, Degenerate C b χ → ∃ w ∈ W,
        ∀ D : Refs k, (∀ i ∈ b.val, D i = C i) → ∀ u ∈ supp (PartI.area D (ball _)), eval w u = χ u := by
  classical
  let I := {b : MaxBlock C // b ≠ a}
  let F (i : I) := (polytopalFacetData hc i.val (hp i.val i.property)).some
  let E (i : I) := blockSpace C i.val.val
  choose L hL using fun i : I => finiteFacetBlockSection (E i) (F i).faces (fun u hu => (F i).inside ⟨u,hu⟩)
  let S (i : I) := ((virtualTrace _).comp ((blockVirtual (E i)).subtype.comp (L i))).range
  letI (i : I) : FiniteDimensional ℝ (S i) := LinearMap.finiteDimensional_range _
  letI : FiniteDimensional ℝ (⨆ i : I, S i : Submodule ℝ C(Dir (k+2),ℝ)) := Submodule.finiteDimensional_iSup S
  let H := (Gluing.lin (k+2)).range ⊔ ⨆ i : I, S i
  let W := unchangedVirtuals C a ⊓ H.comap (virtualTrace _)
  refine ⟨W,inf_le_left,Submodule.finiteDimensional_of_le (S₂:=H) (Submodule.map_le_iff_le_comap.mpr inf_le_right),?_,?_⟩
  · intro s
    refine ⟨Submodule.subset_span (Or.inl ⟨s,rfl⟩),?_⟩
    apply (show (Gluing.lin (k+2)).range ≤ H from le_sup_left)
    exact ⟨s,by ext u; simp [virtualTrace,Gluing.lin]⟩
  · intro b hba χ hχ
    let i : I := ⟨b,hba⟩
    let c (v : (F i).faces) := χ v.val
    let w := (L i c).val
    have hw : w ∈ blockVirtual (blockSpace C b.val) := (L i c).property
    have he (v : (F i).faces) : eval w v.val = χ v.val := hL i c v
    have hd := degenerate_of_facet_values b (F i) hχ hw he
    refine ⟨w,⟨Submodule.subset_span (Or.inr ⟨b,hba,hd⟩),?_⟩,?_⟩
    · exact (show S i ≤ H from (le_iSup S i).trans le_sup_right) ⟨c,rfl⟩
    · obtain ⟨z,hz,hχ'⟩ := degenerate_lift hχ
      intro D fixed u hu
      rw [←hχ']
      exact same_trace_of_facet_values hc b (F i) hw hz (fun v => (he v).trans (congrFun hχ' v.val).symm) D fixed u hu

end AFStability.OneBlock
