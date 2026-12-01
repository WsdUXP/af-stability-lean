import AFStability.IntrinsicAmbientDensity
import AFPart2.ReferenceSlots

/-! The fixed density in Part I, Lemma 4.1 continues to apply when the
outside reference slots are exposed faces. Thicken each outside face and
subtract the unit ball by mixed-volume linearity. This avoids imposing
criticality on the tuple of lower-dimensional faces. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry
variable {k d : ℕ}

def fillBlock (I : Finset (Fin k)) (A : Body (k+2)) (T : Refs k) : Refs k :=
  fun i => if i ∈ I then A else T i

private theorem fixed_density_of_block {T : Refs k} (ht : Critical T)
    (I : Finset (Fin k)) (E : Submodule ℝ (Space (k+2)))
    (block : ∃ a : MaxBlock T, a.val = I) (sameE : blockSpace T I = E)
    (e : Space d ≃ₗᵢ[ℝ] E) (X Y : Body (k+2)) :
    ∃ r : Virtual d, ∀ A : Body d, direction A = ⊤ → ∀ ξ : Area d, IsSurfaceArea A ξ →
      mv (fillBlock I (embeddedBody e A) T) X Y = moment ξ (virtualTrace d r) := by
  obtain ⟨a,rfl⟩ := block
  subst E
  obtain ⟨r,hr⟩ := PartI.critical_volume_density_4_1 ht a e X Y
  refine ⟨r,fun A hA ξ hξ => ?_⟩
  apply hr
  · intro j hj; simp [fillBlock,hj]
  · exact .repeated A hA (fun j hj => by simp [fillBlock,hj]) hξ

private theorem direction_add_ball (K : Body (k+2)) : direction (K+ball _) = ⊤ := by
  apply top_unique
  rw [←direction_ball (k+2)]
  apply Submodule.span_le.mpr
  obtain ⟨v,hv⟩ := K.nonempty
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact Submodule.subset_span ⟨v+x,⟨v,hv,x,hx,rfl⟩,v+y,⟨v,hv,y,hy,rfl⟩,by abel⟩

private theorem fixed_density_of_full_outside {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (T : Refs k)
    (full : ∀ i ∉ a.val, direction (T i) = ⊤) (X Y : Body (k+2)) :
    ∃ r : Virtual d, ∀ A : Body d, direction A = ⊤ → ∀ ξ : Area d, IsSurfaceArea A ξ →
      mv (fillBlock a.val (embeddedBody e A) T) X Y = moment ξ (virtualTrace d r) := by
  let S : Refs k := fun i => if i ∈ a.val then C i else T i
  have grow (i : Fin k) : direction (C i) ≤ direction (S i) := by
    by_cases h : i ∈ a.val
    · simp [S,h]
    · simp [S,h,full i h]
  have dims (b : Finset (Fin k)) := Submodule.finrank_mono
    (show blockSpace C b ≤ blockSpace S b from iSup₂_mono (fun i _ => grow i))
  have fixed : blockSpace S a.val = blockSpace C a.val := by
    unfold blockSpace
    apply iSup_congr; intro i
    apply iSup_congr; intro hi
    simp [S,hi]
  obtain ⟨r,hr⟩ := fixed_density_of_block (critical_of_blockDimensions_le hc dims)
    a.val (blockSpace C a.val) (maximalBlock_survives hc dims a (by rw [fixed])) fixed e X Y
  refine ⟨r,fun A hA ξ hξ => ?_⟩
  have he : fillBlock a.val (embeddedBody e A) T = fillBlock a.val (embeddedBody e A) S := by
    funext j; by_cases h : j ∈ a.val <;> simp [fillBlock,S,h]
  rw [he]; exact hr A hA ξ hξ

/-- For *arbitrary* fixed outside convex bodies, even if they are faces
of empty interior, the dependence on the repeated local body is integration
of one intrinsic virtual density against its surface area measure. -/
theorem density_for_outside_faces {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (T : Refs k) (X Y : Body (k+2)) :
    ∃ r : Virtual d, ∀ A : Body d, direction A = ⊤ → ∀ ξ : Area d, IsSurfaceArea A ξ →
      mv (fillBlock a.val (embeddedBody e A) T) X Y = moment ξ (virtualTrace d r) := by
  classical
  let S (T : Refs k) := ∃ r : Virtual d, ∀ A : Body d, direction A = ⊤ → ∀ ξ : Area d, IsSurfaceArea A ξ →
    mv (fillBlock a.val (embeddedBody e A) T) X Y = moment ξ (virtualTrace d r)
  have he (s : Finset (Fin k)) : s ⊆ a.valᶜ → ∀ T : Refs k,
      (∀ j ∉ a.val, j ∉ s → direction (T j) = ⊤) → S T := by
    induction s using Finset.induction_on with
    | empty =>
      intro _ T h
      exact fixed_density_of_full_outside hc a e T (fun j hj => h j hj (by simp)) X Y
    | @insert i s hi ih =>
      intro hset T h
      have hout : i ∉ a.val := Finset.mem_compl.mp (hset (Finset.mem_insert_self _ _))
      have hs := Finset.Subset.trans (Finset.subset_insert i s) hset
      have step (Z : Body (k+2)) (hz : direction Z = ⊤) : S (Function.update T i Z) := by
        apply ih hs
        intro j hja hjs
        by_cases hji : j = i
        · subst j; simpa using hz
        · rw [Function.update_of_ne hji]
          exact h j hja (by simp [hji,hjs])
      obtain ⟨p,hp⟩ := step (T i+ball _) (direction_add_ball _)
      obtain ⟨m,hm⟩ := step (ball _) (direction_ball _)
      refine ⟨p-m,fun A hA ξ hξ => ?_⟩
      let U := fillBlock a.val (embeddedBody e A) T
      have commute (Z : Body (k+2)) :
          fillBlock a.val (embeddedBody e A) (Function.update T i Z) = Function.update U i Z := by
        funext j
        by_cases hh : j=i
        · subst j; simp [fillBlock,hout]
        · simp [U,fillBlock,Function.update_of_ne hh]
      have h := (referenceSlotLaws_of_areas (PartI.exists_area (k:=k))).expand U i (T i) X Y
        (t:=1) zero_lt_one
      have hu : Function.update U i (T i) = U := by
        funext j; by_cases hj : j=i
        · subst j; simp [U,fillBlock,hout]
        · simp [Function.update_of_ne hj]
      simp only [one_smul,one_mul,hu] at h
      have h1 := hp A hA ξ hξ
      have h2 := hm A hA ξ hξ
      rw [commute] at h1 h2
      have hmom : moment ξ (virtualTrace d (p-m)) =
          moment ξ (virtualTrace d p) - moment ξ (virtualTrace d m) :=
        ((momentLinear ξ).comp (virtualTrace d)).map_sub p m
      change mv U X Y = _
      rw [hmom,←h1,←h2,h]; ring
  exact he a.valᶜ (Finset.Subset.refl _) T (fun j h1 h2 => False.elim (h2 (Finset.mem_compl.mpr h1)))

end AFStability.Graph
