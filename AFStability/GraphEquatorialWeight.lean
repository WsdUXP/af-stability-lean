import AFStability.GraphEquatorialDensity
import AFStability.GraphFaceMeasure

/-! Equatorial arc weights from lower-dimensional exposed-face mixed volume.
The two free ambient test bodies are the relative unit disk in the plane
of the arc. Projection (2.5) recovers the face volume in its orthogonal
complement, including when that complement is exactly the critical block. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry
variable {k d : ℕ}

def planeDiskArea (P : Submodule ℝ (Space (k+2))) : ℝ :=
  let disk : Set P := Subtype.val ⁻¹' (subspaceBall P).carrier
  polarization volume [disk,disk]

/-- The unnormalized codimension-two mixed volume, in the orthogonal
complement of the edge plane. Each entry is an actual projected face. -/
def projectedEdgeVolume (P : Submodule ℝ (Space (k+2))) (T : Refs k) : ℝ :=
  polarization volume (List.ofFn fun i => Pᗮ.orthogonalProjection '' (T i).carrier)

private theorem list_index_polar {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W]
    (μ : Measure W) (l : List (Fin k)) (h : l.Nodup) (all : ∀ i, i ∈ l)
    (F : Fin k → Set W) : polarization μ (l.map F) = polarization μ (List.ofFn F) := by
  classical
  have he : Function.Bijective l.get := ⟨List.nodup_iff_injective_get.mp h,fun i =>
    (List.mem_iff_get.mp (all i))⟩
  let e := Equiv.ofBijective l.get he
  have hl : l.length = k := by simpa using Fintype.card_congr e
  have hm : l.map F = List.ofFn (F ∘ l.get) := by rw [←List.map_ofFn,List.ofFn_get]
  rw [hm,ofFn_indexPolar,ofFn_indexPolar]
  change indexPolar μ l.length (F ∘ l.get) = indexPolar μ k F
  exact (congrArg (fun m => indexPolar μ m (F ∘ l.get)) hl).trans
    (indexPolar_congr μ k e F (F ∘ l.get) (fun _ => rfl)).symm

private theorem complementary_face_volume (P : Submodule ℝ (Space (k+2))) (T : Refs k)
    (i : Fin k) : complementVolume (Function.update T i (subspaceBall P)) {i} P (T i) =
      projectedEdgeVolume P T := by
  classical
  let s : Finset (Fin k) := Finset.univ \ {i}
  let l := i :: s.sort (· ≤ ·)
  let F (j : Fin k) := Pᗮ.orthogonalProjection '' (T j).carrier
  have hn : l.Nodup := by simp [l,s]
  have ha (j : Fin k) : j ∈ l := by by_cases h : j=i <;> simp [h,l,s]
  change polarization volume (_ :: _) = _
  have ht : (s.sort (· ≤ ·)).map (fun j => Pᗮ.orthogonalProjection '' ((Function.update T i (subspaceBall P)) j).carrier)
      = (s.sort (· ≤ ·)).map F := by
    apply List.map_congr_left
    intro j hj
    have hji : j ≠ i := by simpa [s] using hj
    rw [Function.update_of_ne hji]
  change polarization volume (F i :: (s.sort (· ≤ ·)).map _) = _
  rw [ht]
  exact list_index_polar volume l hn ha F

private theorem singleton_disk (P : Submodule ℝ (Space (k+2))) (T : Refs k) (i : Fin k) :
    intrinsicFor (Function.update T i (subspaceBall P)) {i} P (subspaceBall P) = planeDiskArea P := by
  classical
  have hP : (subspaceBall P).carrier ⊆ P := fun _ h => h.2
  simp [intrinsicFor,planeDiskArea,referenceIn_of_subset P hP]

theorem disk_volume_factor (P : Submodule ℝ (Space (k+2))) (hP : Module.finrank ℝ P = 2)
    (T : Refs k) (i : Fin k) :
    mv T (subspaceBall P) (subspaceBall P) =
      planeDiskArea P * projectedEdgeVolume P T / (Nat.choose (k+2) 2 : ℝ) := by
  classical
  let B := subspaceBall P
  let U := Function.update T i B
  have hr : Module.finrank ℝ P = ({i} : Finset (Fin k)).card + 1 := by simpa using hP
  have hloc : ∀ j ∈ ({i} : Finset (Fin k)), direction (U j) ≤ P := by
    intro j hj
    simp only [Finset.mem_singleton] at hj
    subst j; simp [U,B,direction_subspaceBall]
  have hB : B.carrier ⊆ P := fun _ h => h.2
  calc
    _ = mv U (T i) B := mv_exchange_ref _ _ _ _
    _ = mv U B (T i) := mv_symm _ _ _
    _ = _ := by
      rw [PartI.saturated_projection U {i} P hr hloc B (T i) hB]
      simp only [U,B,singleton_disk,complementary_face_volume,Finset.card_singleton]

theorem planeDiskArea_ne_zero (P : Submodule ℝ (Space (k+2))) (hP : Module.finrank ℝ P = 2)
    (i : Fin k) : planeDiskArea P ≠ 0 := by
  let T : Refs k := fun _ => ball _
  have hp : 0 < mv T (subspaceBall P) (subspaceBall P) := by
    apply (PartI.dimension_criterion k _ _ _).2.mpr
    simp only [direction_subspaceBall]
    intro J
    change J.card ≤ Module.finrank ℝ (blockSpace T J) ∧
      J.card + 1 ≤ Module.finrank ℝ ↥(blockSpace T J ⊔ P) ∧
      J.card + 1 ≤ Module.finrank ℝ ↥(blockSpace T J ⊔ P) ∧
      J.card + 2 ≤ Module.finrank ℝ ↥(blockSpace T J ⊔ P ⊔ P)
    by_cases hJ : J.Nonempty
    · obtain ⟨j,hj⟩ := hJ
      have hh : blockSpace T J = ⊤ := by
        apply top_unique
        exact (direction_ball _).symm.le.trans (le_iSup₂_of_le j hj le_rfl)
      have hcard := J.card_le_univ
      simp only [Fintype.card_fin] at hcard
      have hdim : Module.finrank ℝ (blockSpace T J) = k+2 :=
        (congrArg (fun M : Submodule ℝ (Space (k+2)) => Module.finrank ℝ M) hh).trans
          (finrank_top _ _ |>.trans finrank_euclideanSpace_fin)
      have h1 := Submodule.finrank_mono (le_sup_left : blockSpace T J ≤ blockSpace T J ⊔ P)
      have h2 := Submodule.finrank_mono (le_sup_left : blockSpace T J ⊔ P ≤ blockSpace T J ⊔ P ⊔ P)
      exact ⟨by omega,by omega,by omega,by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
      have h1 := Submodule.finrank_mono (le_sup_right : P ≤ blockSpace T ∅ ⊔ P)
      have h2 := Submodule.finrank_mono (le_sup_right : P ≤ blockSpace T ∅ ⊔ P ⊔ P)
      simp only [Finset.card_empty,zero_add]
      exact ⟨Nat.zero_le _,by omega,by omega,by omega⟩
  intro hz
  rw [disk_volume_factor P hP T i,hz,zero_mul,zero_div] at hp
  exact hp.false

/-- Fixed outside projected-face bodies on an equatorial edge give a
single continuous intrinsic moment. The proof uses (2.5) with no
nondegeneracy assumption on the outside faces. -/
theorem projected_edge_moment {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (T : Refs k)
    (P : Submodule ℝ (Space (k+2))) (hP : Module.finrank ℝ P = 2) :
    ∃ g : C(Dir d,ℝ), ∀ A : Body d, direction A = ⊤ → ∀ ξ : Area d, IsSurfaceArea A ξ →
      projectedEdgeVolume P (fillBlock a.val (embeddedBody e A) T) / (k+1 : ℝ) = moment ξ g := by
  obtain ⟨i,_⟩ := a.property.1.1
  obtain ⟨r,hr⟩ := density_for_outside_faces hc a e T (subspaceBall P) (subspaceBall P)
  let N := (Nat.choose (k+2) 2 : ℝ)
  let c := N / planeDiskArea P / (k+1 : ℝ)
  have hc' := planeDiskArea_ne_zero P hP i
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast (Nat.choose_pos (show 2 ≤ k+2 by omega)).ne'
  refine ⟨c • virtualTrace d r,fun A hA ξ hξ => ?_⟩
  have h := (hr A hA ξ hξ).symm.trans (disk_volume_factor P hP _ i)
  rw [show moment ξ (c • virtualTrace d r) = c * moment ξ (virtualTrace d r) from
    (momentLinear ξ).map_smul c _, h]
  change _ = (N / planeDiskArea P / _) * (planeDiskArea P * _ / N)
  field_simp

theorem exposedBody_of_orthogonal {n : ℕ} (E : Submodule ℝ (Space n)) (K : Body n)
    (hK : K.carrier ⊆ E) (u : Dir n) (hu : (u : Space n) ∈ Eᗮ) : exposedBody K u = K := by
  have hzero (x) (hx : x ∈ K.carrier) : inner ℝ x (u : Space n) = 0 :=
    (Submodule.mem_orthogonal E _).mp hu _ (hK hx)
  obtain ⟨y,hy,he⟩ := exists_supportPoint K u
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,(hzero x h).trans ((hzero y hy).symm.trans he)⟩⟩

/-- On the equator the exposed face of the varying local body is its whole
body. Every remaining entry in the weight is the actual fixed exposed face.
On any stratum having the same outside faces this moment applies throughout. -/
theorem equatorial_edge_moment {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (u : Dir (k+2))
    (P : Submodule ℝ (Space (k+2))) (hP : Module.finrank ℝ P = 2) :
    ∃ g : C(Dir d,ℝ), ∀ v : Dir (k+2), (v : Space (k+2)) ∈ (blockSpace C a.val)ᗮ →
      (∀ j ∉ a.val, exposedBody (C j) v = exposedBody (C j) u) →
      ∀ A : Body d, direction A = ⊤ → ∀ ξ : Area d, IsSurfaceArea A ξ →
        projectedEdgeVolume P (fun j => exposedBody (intrinsicReplacement C a e A j) v) /
          (k+1 : ℝ) = moment ξ g := by
  obtain ⟨g,hg⟩ := projected_edge_moment hc a e (fun j => exposedBody (C j) u) P hP
  refine ⟨g,fun v hv hs A hA ξ hξ => ?_⟩
  have he : (fun j => exposedBody (intrinsicReplacement C a e A j) v) =
      fillBlock a.val (embeddedBody e A) (fun j => exposedBody (C j) u) := by
    funext j
    by_cases hj : j ∈ a.val
    · simpa [intrinsicReplacement,fillBlock,hj] using
        exposedBody_of_orthogonal _ _ (embeddedBody_inside e A) v hv
    · simpa [intrinsicReplacement,fillBlock,hj] using hs j hj
  rw [he]; exact hg A hA ξ hξ

end AFStability.Graph
