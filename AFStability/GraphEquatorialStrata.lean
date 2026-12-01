import AFStability.GraphEquatorialWeight
import AFStability.GraphFacePatterns

/-! Equatorial spherical normal cones are indexed by the exposed faces of
the fixed outside polytopes. The nonzero volume condition determines the
edge plane from this finite list, independently of the varying local body. -/
noncomputable section
open Set MeasureTheory
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry
variable {k d : ℕ}

abbrev Outside {k : ℕ} (I : Finset (Fin k)) := {i : Fin k // i ∉ I}

def outsideFaces {C : Refs k} (a : MaxBlock C) (u : Dir (k+2)) :
    Outside a.val → Body (k+2) := fun j => exposedBody (C j.val) u

/-- The subspace parallel to the sum of the relative full-dimensional block
body and the fixed exposed faces. Its orthogonal complement contains every
normal direction in this stratum. -/
def equatorialFaceSpan {C : Refs k} (a : MaxBlock C) (T : Outside a.val → Body (k+2)) :=
  blockSpace C a.val ⊔ ⨆ j, direction (T j)

def twoNormalPlane {n : ℕ} (u v : Dir n) : Submodule ℝ (Space n) :=
  Submodule.span ℝ {(u : Space n),(v : Space n)}

private theorem perpendicular_to_face {n : ℕ} (K : Body n) (u : Dir n) :
    (u : Space n) ∈ (direction (exposedBody K u))ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  let L := (innerSL ℝ (u : Space n)).toLinearMap
  have sub : direction (exposedBody K u) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,q,hq,rfl⟩
    change inner ℝ (u : Space n) (p-q) = 0
    rw [real_inner_comm,inner_sub_left]
    exact sub_eq_zero.mpr (hp.2.trans hq.2.symm)
  exact (real_inner_comm _ _).trans (sub hx)

theorem normal_mem_equatorial_plane {C : Refs k} (a : MaxBlock C) (u : Dir (k+2))
    (hu : (u : Space (k+2)) ∈ (blockSpace C a.val)ᗮ) :
    (u : Space (k+2)) ∈ (equatorialFaceSpan a (outsideFaces a u))ᗮ := by
  let L := (innerSL ℝ (u : Space (k+2))).toLinearMap
  have hker {U : Submodule ℝ (Space (k+2))} (h : (u : Space (k+2)) ∈ Uᗮ) : U ≤ L.ker := by
    intro x hx
    change inner ℝ (u : Space (k+2)) x = 0
    exact (real_inner_comm _ _).trans ((Submodule.mem_orthogonal _ _).mp h x hx)
  have he : equatorialFaceSpan a (outsideFaces a u) ≤ L.ker :=
    sup_le (hker hu) (iSup_le (fun j => hker (perpendicular_to_face (C j.val) u)))
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  exact (real_inner_comm _ _).trans (he hx)

private theorem edge_face_tuple {C : Refs k} (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (A : Body d)
    (u : Dir (k+2)) (hu : (u : Space (k+2)) ∈ (blockSpace C a.val)ᗮ) :
    (fun j => exposedBody (intrinsicReplacement C a e A j) u) =
      fillBlock a.val (embeddedBody e A) (fun j => exposedBody (C j) u) := by
  funext j
  by_cases hj : j ∈ a.val
  · simpa [intrinsicReplacement,fillBlock,hj] using exposedBody_of_orthogonal _ _ (embeddedBody_inside e A) u hu
  · simp [intrinsicReplacement,fillBlock,hj]

/-- On a nonzero arc, two independent directions in the same fixed
face stratum recover its entire normal plane. This is the codimension-two
step in the equatorial argument of Lemma 1.7. -/
theorem equatorial_plane_of_nonzero {C : Refs k} (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (A : Body d)
    (u v : Dir (k+2)) (hu : (u : Space (k+2)) ∈ (blockSpace C a.val)ᗮ)
    (hv : (v : Space (k+2)) ∈ (blockSpace C a.val)ᗮ) (hs : outsideFaces a u = outsideFaces a v)
    (hP : Module.finrank ℝ (twoNormalPlane u v) = 2)
    (hnz : projectedEdgeVolume (twoNormalPlane u v) (fun j => exposedBody (intrinsicReplacement C a e A j) u) ≠ 0) :
    twoNormalPlane u v = (equatorialFaceSpan a (outsideFaces a u))ᗮ := by
  let P := twoNormalPlane u v
  let S := equatorialFaceSpan a (outsideFaces a u)
  let T := fillBlock a.val (embeddedBody e A) (fun j => exposedBody (C j) u)
  rw [edge_face_tuple a e A u hu] at hnz
  have hu' := normal_mem_equatorial_plane a u hu
  have hv' := normal_mem_equatorial_plane a v hv
  rw [← hs] at hv'
  have hplanes : P ≤ Sᗮ := Submodule.span_le.mpr (by
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hu'
    · exact hv' )
  have hinc : S ≤ Pᗮ := (Submodule.le_orthogonal_iff_le_orthogonal).mp hplanes
  have hfaces (j : Fin k) : direction (T j) ≤ S := by
    by_cases hj : j ∈ a.val
    · change direction (fillBlock a.val _ _ j) ≤ _
      rw [fillBlock,if_pos hj]
      apply le_trans _ le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact (blockSpace C a.val).sub_mem (embeddedBody_inside e A hx) (embeddedBody_inside e A hy)
    · change direction (fillBlock a.val _ _ j) ≤ _
      rw [fillBlock,if_neg hj]
      exact (le_iSup (fun l : Outside a.val => direction (outsideFaces a u l)) ⟨j,hj⟩).trans le_sup_right
  obtain ⟨i,_⟩ := a.property.1.1
  have hn := disk_volume_factor P hP T i
  have hchoose : (Nat.choose (k+2) 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show 2 ≤ k+2 by omega)).ne'
  have hm : mv T (subspaceBall P) (subspaceBall P) ≠ 0 := by
    rw [hn]
    exact div_ne_zero (mul_ne_zero (planeDiskArea_ne_zero P hP i) hnz) hchoose
  have hd := ((PartI.dimension_criterion k _ _ _).2.mp
    (lt_of_le_of_ne (PartI.nonnegative T _ _) hm.symm) Finset.univ).1
  simp only [Finset.card_univ,Fintype.card_fin] at hd
  have hm' := Submodule.finrank_mono (show blockSpace T Finset.univ ≤ S from iSup₂_le (fun j _ => hfaces j))
  have hperp := P.finrank_add_finrank_orthogonal
  have hspace : Module.finrank ℝ (Space (k+2)) = k+2 := by simp [Space]
  rw [hspace,hP] at hperp
  have heq : S = Pᗮ := Submodule.eq_of_le_of_finrank_le hinc (by omega)
  change P = Sᗮ
  rw [heq,Submodule.orthogonal_orthogonal]

/-- A common finite signature of continuous tests for every equatorial
arc, including arcs that become zero or appear under a replacement.
Directions in the same fixed normal-fan stratum share their index. -/
theorem finite_equatorial_edge_moments {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (hp : ∀ i ∉ a.val, isPoly (C i)) :
    ∃ (m : ℕ) (g : Fin m → C(Dir d,ℝ)), ∀ u v : Dir (k+2),
      (u : Space (k+2)) ∈ (blockSpace C a.val)ᗮ → (v : Space (k+2)) ∈ (blockSpace C a.val)ᗮ →
      outsideFaces a u = outsideFaces a v → Module.finrank ℝ (twoNormalPlane u v) = 2 →
      ∀ A B : Body d, direction A = ⊤ → direction B = ⊤ → ∀ ξ η : Area d,
      IsSurfaceArea A ξ → IsSurfaceArea B η → (∀ i, moment ξ (g i) = moment η (g i)) →
      projectedEdgeVolume (twoNormalPlane u v) (fun j => exposedBody (intrinsicReplacement C a e A j) u) =
      projectedEdgeVolume (twoNormalPlane u v) (fun j => exposedBody (intrinsicReplacement C a e B j) u) := by
  classical
  let L := range (outsideFaces a)
  have hL : L.Finite := (verticesOfPoly (fun i : Outside a.val => C i.val) (fun i => hp _ i.property)).finite_exposed_tuples
  let F := {t : L // Module.finrank ℝ (equatorialFaceSpan a t.val)ᗮ = 2}
  letI : Fintype L := hL.fintype
  letI : Fintype F := inferInstanceAs (Fintype (Subtype _))
  choose rep hrep using fun t : L => t.property
  choose g hg using fun t : F => equatorial_edge_moment hc a e (rep t.val)
    (equatorialFaceSpan a t.val.val)ᗮ t.property
  let N := Fintype.equivFin F
  refine ⟨Fintype.card F,fun i => g (N.symm i),?_⟩
  intro u v hu hv hs hP A B hA hB ξ η hξ hη match'
  let P := twoNormalPlane u v
  let V (A : Body d) := projectedEdgeVolume P (fun j => exposedBody (intrinsicReplacement C a e A j) u)
  by_cases h : V A = 0 ∧ V B = 0
  · exact h.1.trans h.2.symm
  have eqn : P = (equatorialFaceSpan a (outsideFaces a u))ᗮ := by
    by_cases hA0 : V A = 0
    · exact equatorial_plane_of_nonzero a e B u v hu hv hs hP (fun he => h ⟨hA0,he⟩)
    · exact equatorial_plane_of_nonzero a e A u v hu hv hs hP hA0
  let f : L := ⟨outsideFaces a u,⟨u,rfl⟩⟩
  let t : F := ⟨f,eqn ▸ hP⟩
  have fixed (j : Fin k) (hj : j ∉ a.val) : exposedBody (C j) u = exposedBody (C j) (rep f) :=
    (congrFun (hrep f) ⟨j,hj⟩).symm
  have m1 := hg t u hu fixed A hA ξ hξ
  have m2 := hg t u hu fixed B hB η hη
  have m3 : moment ξ (g t) = moment η (g t) := by simpa [N] using match' (N t)
  have hdiv := m1.trans (m3.trans m2.symm)
  change _ / (k+1 : ℝ) = _ / (k+1 : ℝ) at hdiv
  change V A = V B
  dsimp [V]
  rw [eqn]
  exact (div_left_inj' (by positivity : (k+1 : ℝ) ≠ 0)).mp hdiv

end AFStability.Graph
