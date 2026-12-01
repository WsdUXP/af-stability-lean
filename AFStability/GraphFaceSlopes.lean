import AFStability.GraphSubdivision
import AFPart2.FaceEstimates

/-! Right slopes at every point of the spherical fan.  For a polytopal
support function the right angular derivative along the tangent `a` is the
support of its exposed face in that tangent. This is the local ingredient
relating the metric-graph operator to polytopal mixed-area atoms. -/
noncomputable section
open Filter Set AFPart2.Geometry
open scoped Topology
namespace AFStability.Graph
variable {n : ℕ}

private theorem le_support_vector (K : Body n) (x : Space n) {p : Space n} (hp : p ∈ K.carrier) :
    inner ℝ p x ≤ homogeneousSupport K x := by
  unfold homogeneousSupport
  have hb : BddAbove ((fun y : Space n => inner ℝ y x) '' K.carrier) :=
    K.isCompact'.bddAbove_image (continuous_id.inner continuous_const).continuousOn
  exact le_csSup hb ⟨p,hp,rfl⟩

private theorem inner_circle (p u a : Space n) (t : ℝ) :
    inner ℝ p (circle u a t) = Real.cos t * inner ℝ p u + Real.sin t * inner ℝ p a := by
  simp [circle,inner_add_right,real_inner_smul_right]

/-- The angular restriction has an exact trigonometric expression on a
right neighborhood of each direction (including directions shared by many
normal cones). The outgoing slope is an attained exposed-face support. -/
theorem face_slope_germ (K : Body n) (hK : isPoly K) (u : Dir n) (a : Space n) :
    ∃ p ∈ (exposedBody K u).carrier,
      (∀ y ∈ (exposedBody K u).carrier, inner ℝ y a ≤ inner ℝ p a) ∧
      (∀ᶠ t : ℝ in 𝓝[Set.Ici 0] 0, homogeneousSupport K (circle u.val a t) =
        Real.cos t * supportFn K u + Real.sin t * inner ℝ p a) := by
  classical
  let P := verticesOfPoly (fun _ : Unit => K) (fun _ => hK)
  let V := P.nodes ()
  let A := V.filter fun p => inner ℝ p u.val = supportFn K u
  obtain ⟨w,hw,he,_⟩ := P.maxEq () u.val
  have hwA : w ∈ A := Finset.mem_filter.mpr ⟨hw,he⟩
  obtain ⟨p,hp,hmax⟩ := A.exists_max_image (fun x => inner ℝ x a) ⟨w,hwA⟩
  obtain ⟨hpV,hp0⟩ := Finset.mem_filter.mp hp
  have hpK := P.inside () p hpV
  have hpF : p ∈ (exposedBody K u).carrier := ⟨hpK,hp0⟩
  have meets (q : ↥V) : ∀ᶠ t : ℝ in 𝓝[Set.Ici 0] 0,
      inner ℝ q.val (circle u.val a t) ≤ inner ℝ p (circle u.val a t) := by
    by_cases h : inner ℝ q.val u.val = supportFn K u
    · have hqa := hmax q.val (Finset.mem_filter.mpr ⟨q.property,h⟩)
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ) < Real.pi from Real.pi_pos)).filter_mono nhdsWithin_le_nhds] with t ht htπ
      rw [inner_circle,inner_circle,h,hp0]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hqa (Real.sin_nonneg_of_nonneg_of_le_pi ht htπ.le))
    · have hlt : inner ℝ q.val u.val < inner ℝ p u.val := by
        rw [hp0]
        exact lt_of_le_of_ne (inner_le_supportFn K u (P.inside () _ q.property)) h
      have hq : Continuous (fun t => inner ℝ q.val (circle u.val a t)) := by unfold circle; fun_prop
      have hp' : Continuous (fun t => inner ℝ p (circle u.val a t)) := by unfold circle; fun_prop
      have H := Filter.Tendsto.eventually_lt (hq.tendsto 0) (hp'.tendsto 0) (by simpa [circle] using hlt)
      exact (H.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
  have H : ∀ᶠ t : ℝ in 𝓝[Set.Ici 0] 0, homogeneousSupport K (circle u.val a t) =
      Real.cos t * supportFn K u + Real.sin t * inner ℝ p a := by
    filter_upwards [Filter.eventually_all.mpr meets] with t ht
    obtain ⟨q,hq,he',hqmax⟩ := P.maxEq () (circle u.val a t)
    rw [← he',← hp0,← inner_circle]
    exact le_antisymm (ht ⟨q,hq⟩) (hqmax p hpV)
  refine ⟨p,hpF,?_,H⟩
  intro y hy
  have hg := H.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, t < Real.pi := (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,htπ,heq⟩ := (hpos.and (hsmall.and hg)).exists
  have hle := le_support_vector K (circle u.val a t) hy.1
  rw [inner_circle,heq,show inner ℝ y u.val = supportFn K u from hy.2] at hle
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hle) (Real.sin_pos_of_pos_of_lt_pi ht htπ)

/-- The intrinsic support number of the projected exposed face is the
right angular derivative, with the original spherical arclength parameter. -/
theorem hasDerivWithinAt_exposed_face (K : Body n) (hK : isPoly K) (u : Dir n)
    (a : faceSpace u) :
    HasDerivWithinAt (fun t => homogeneousSupport K (circle u.val a.val t))
      (sSup ((fun y : faceSpace u => inner ℝ y a) '' (projectedFace K u).carrier)) (Ici 0) 0 := by
  obtain ⟨p,hp,hmax,hg⟩ := face_slope_germ K hK u a.val
  have hval : sSup ((fun y : faceSpace u => inner ℝ y a) '' (projectedFace K u).carrier) = inner ℝ p a.val := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨(faceSpace u).orthogonalProjection p,⟨p,hp,rfl⟩,?_⟩,?_⟩
    · exact (faceSpace u).inner_orthogonalProjection_eq_of_mem_right a p
    · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ((faceSpace u).inner_orthogonalProjection_eq_of_mem_right a y).le.trans (hmax y hy)
  rw [hval]
  have H := ((Real.hasDerivAt_cos 0).mul_const (supportFn K u)).add
    ((Real.hasDerivAt_sin 0).mul_const (inner ℝ p a.val))
  have H' : HasDerivWithinAt (fun t => Real.cos t * supportFn K u + Real.sin t * inner ℝ p a.val)
      (inner ℝ p a.val) (Ici 0) 0 := by simpa using H.hasDerivWithinAt (s := Ici 0)
  exact H'.congr_of_eventuallyEq hg (by simp [circle,homogeneousSupport,supportFn])

end AFStability.Graph
