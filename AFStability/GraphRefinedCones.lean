import AFStability.GraphGlobalCones

/-! A fine normal fan covering an actual two-dimensional cone can use at
most two of its independent incident facet rays at each point of the cone.
All nonzero rays in such an expansion stay within the coarse cone. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

theorem facets_in_twoCone {R : Body n} (hs : simple R) {u v w : Dir n}
    (h : IncidentPair R u v) (hw : w ∈ twoCone u v) (hf : w ∈ facetNormals R) : w = u ∨ w = v := by
  obtain ⟨y,hy,hi⟩ := h.isolate hs
  have hn := normal_eq_twoCone hs hy h.1 hi
  have mem : w ∈ incident R y := ⟨hn.symm ▸ hw,hf⟩
  simpa only [hi,mem_insert_iff,mem_singleton_iff] using mem

theorem positive_ray_shared {I : Type*} [Fintype I] (N : I → Dir n) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) {w : Dir n} (he : w.val = ∑ i, c i • (N i).val)
    {R : Body n} {x y : Space n} (hy : y ∈ R.carrier)
    (hN : ∀ i, c i ≠ 0 → N i ∈ normalsAt R x)
    (wx : w ∈ normalsAt R x) (wy : w ∈ normalsAt R y) :
    ∀ i, c i ≠ 0 → N i ∈ normalsAt R y := by
  let δ (i : I) := c i * (linearFn x (N i) - linearFn y (N i))
  have pos (i : I) : 0 ≤ δ i := by
    by_cases hz : c i = 0
    · simp [δ,hz]
    · change 0 ≤ c i * _
      rw [show linearFn x (N i) = supportFn R (N i) from hN i hz]
      exact mul_nonneg (hc i) (sub_nonneg.mpr (inner_le_supportFn R _ hy))
  have ev (z : Space n) : linearFn z w = ∑ i, c i * linearFn z (N i) := by
    simp [linearFn,he,inner_sum,real_inner_smul_right]
  have hw := (show linearFn x w = supportFn R w from wx).trans (Eq.symm wy)
  rw [ev,ev] at hw
  have hsum : ∑ i, δ i = 0 := by simp only [δ,mul_sub,Finset.sum_sub_distrib,hw,sub_self]
  intro i hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp hsum i (Finset.mem_univ _)
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)
  exact heq.symm.trans (hN i hi)

def openTwoCone (u v : Dir n) : Set (Dir n) :=
  {w | ∃ s > (0 : ℝ), ∃ t > (0 : ℝ), w.val = s • u.val + t • v.val}

theorem fine_twoCone_cover_of_normal_cone {R F : Body n} (hf : simple F) (ref : refines F R)
    {u v : Dir n} {y : Space n} (hy : y ∈ R.carrier) (cone : normalsAt R y = twoCone u v) {w : Dir n} (hw : w ∈ twoCone u v) :
    w ∈ facetNormals F ∨ ∃ p q : Dir n, IncidentPair F p q ∧ p ∈ twoCone u v ∧ q ∈ twoCone u v ∧
        w ∈ openTwoCone p q := by
  classical
  obtain ⟨z,hz,hzw⟩ := exists_supportPoint F w
  have hwz : w ∈ normalsAt F z := hzw
  obtain ⟨x,_,map⟩ := ref z hz
  let H := facetHalfspacesOfFullPolytope F hf.1 hf.2.1
  let ind := simple_incident_independent H hf z hz
  let G := generation_of_independent_active_normals H (simple_incident_independent H hf)
  obtain ⟨c,hc,act,exp⟩ := G.generate z hz w hwz
  let S := Finset.univ.filter (fun i : ↥G.rays => c i ≠ 0)
  have mem (i : ↥G.rays) : i ∈ S ↔ c i ≠ 0 := by simp [S]
  have shared := positive_ray_shared (fun i : ↥G.rays => i.val) c hc exp hy (fun i h => map (act i h)) (map hwz) (cone.symm ▸ hw)
  have inside (i : ↥G.rays) (h : i ∈ S) : i.val ∈ twoCone u v := cone ▸ shared i ((mem i).mp h)
  let V := Submodule.span ℝ ({u.val,v.val} : Set (Space n))
  have span (i : ↥S) : (i.val.val : Space n) ∈ V := by
    obtain ⟨s,_,t,_,e⟩ := inside i.val i.property
    rw [e]
    exact V.add_mem (V.smul_mem s (Submodule.subset_span (mem_insert _ _)))
      (V.smul_mem t (Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))))
  let inc (i : ↥S) : incident F z := ⟨i.val.val,act i.val ((mem i.val).mp i.property),G.facets ▸ i.val.property⟩
  have inj : Function.Injective inc := fun i j h => Subtype.ext (Subtype.ext (congrArg (fun q : incident F z => q.val) h))
  let m (i : ↥S) : V := ⟨i.val.val,span i⟩
  have independent : LinearIndependent ℝ m := (ind.comp inc inj).of_comp V.subtype
  have rank : Module.finrank ℝ V ≤ 2 := by
    let s : Finset (Space n) := {u.val,v.val}
    have eq : V = Submodule.span ℝ (s : Set (Space n)) := by simp [s,V]
    rw [eq]
    exact (finrank_span_finset_le_card s).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  have card : S.card ≤ 2 := by simpa using independent.fintype_card_le_finrank.trans rank
  have rep : w.val = ∑ i ∈ S, c i • (i.val : Space n) := by
    rw [exp]
    exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      have h := not_not.mp (mt (mem i).mpr hi)
      simp [h])).symm
  by_cases small : S.card ≤ 1
  · have ne : S.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at rep
      have hnorm := congrArg norm rep
      simp at hnorm
    obtain ⟨i,eq⟩ := Finset.card_eq_one.mp (Nat.le_antisymm small (Finset.card_pos.mpr ne))
    rw [eq,Finset.sum_singleton] at rep
    have hc1 : c i = 1 := by simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc i)] using (congrArg norm rep).symm
    rw [hc1,one_smul] at rep
    have wh : w = i.val := Subtype.ext rep
    exact Or.inl (wh ▸ (show i.val ∈ facetNormals F from G.facets ▸ i.property))
  · obtain ⟨i,j,ij,eq⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
    have mi : i ∈ S := by simp [eq]
    have mj : j ∈ S := by simp [eq]
    have diff : i.val ≠ j.val := fun h => ij (Subtype.ext h)
    refine Or.inr ⟨i.val,j.val,⟨diff,z,hz,⟨act i ((mem i).mp mi),G.facets ▸ i.property⟩,⟨act j ((mem j).mp mj),G.facets ▸ j.property⟩⟩,
      inside i mi,inside j mj,c i,lt_of_le_of_ne (hc i) ((mem i).mp mi).symm,c j,lt_of_le_of_ne (hc j) ((mem j).mp mj).symm,?_⟩
    simpa [eq,ij] using rep

theorem fine_twoCone_cover {R F : Body n} (hr : simple R) (hf : simple F) (ref : refines F R)
    {u v : Dir n} (pair : IncidentPair R u v) {w : Dir n} (hw : w ∈ twoCone u v) :
    w ∈ facetNormals F ∨ ∃ p q : Dir n, IncidentPair F p q ∧ p ∈ twoCone u v ∧ q ∈ twoCone u v ∧
        w ∈ openTwoCone p q := by
  classical
  obtain ⟨y,hy,hi⟩ := pair.isolate hr
  have cone := normal_eq_twoCone hr hy pair.1 hi
  exact fine_twoCone_cover_of_normal_cone hf ref hy cone hw

end AFStability.Graph
