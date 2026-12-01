import AFPart2.ReferenceSlots
import Mathlib.MeasureTheory.Group.Action

/-! Moving one point of each reference body to zero preserves the ambient
mixed volume, intrinsic block volumes and all block direction spaces. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFPart2.Geometry
variable {k n : ℕ}

def Translated {E : Type*} [AddCommGroup E] (s t : Set E) : Prop :=
  ∃ v : E, t = {v} + s

private theorem translated_refl {E : Type*} [AddCommGroup E] (s : Set E) : Translated s s :=
  ⟨0, by simp⟩

private theorem sum_translated {E ι : Type*} [AddCommGroup E] (s : Finset ι)
    (A B : ι → Set E) (h : ∀ i, Translated (A i) (B i)) :
    Translated (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [translated_refl]
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := h i
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b,?_⟩
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ha,hb,← singleton_add_singleton]
    ac_rfl

/-- Independent translations in any list of slots preserve its finite
difference polarization for a translation-invariant measure. -/
theorem polarization_of_translated {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (μ : Measure E) [μ.IsAddLeftInvariant] {A B : List (Set E)}
    (h : List.Forall₂ Translated A B) : polarization μ A = polarization μ B := by
  classical
  let e : Fin B.length ≃ Fin A.length := finCongr h.length_eq.symm
  calc
    _ = indexPolar μ A.length A.get := by simp [polarization,indexPolar]
    _ = indexPolar μ A.length (fun i => A.get (e i)) := indexPolar_congr _ _ e _ _ (fun _ => rfl)
    _ = indexPolar μ A.length B.get := by
      unfold indexPolar
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      obtain ⟨t,ht⟩ := sum_translated s (fun i => A.get (e i)) B.get
        (fun i => h.get (e i).isLt i.isLt)
      rw [ht,Set.singleton_add,Set.image_add_left,measure_preimage_add]
    _ = polarization μ B := by rw [h.length_eq]; simp [polarization,indexPolar]

def recenteredBody (K : Body n) : Body n := K + pointBody (-K.nonempty'.choose)

theorem recentered_carrier (K : Body n) :
    (recenteredBody K).carrier = (fun x : Space n => x - K.nonempty'.choose) '' K.carrier := by
  change K.carrier + {-K.nonempty'.choose} = _
  simp only [Set.add_singleton,sub_eq_add_neg]

theorem zero_mem_recentered (K : Body n) : (0 : Space n) ∈ (recenteredBody K).carrier := by
  rw [recentered_carrier]
  exact ⟨_,K.nonempty'.choose_spec,sub_self _⟩

theorem direction_recentered (K : Body n) : direction (recenteredBody K) = direction K := by
  unfold direction
  rw [recentered_carrier]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨p,hp,q,hq,(sub_sub_sub_cancel_right p q _).symm⟩
  · rintro ⟨p,hp,q,hq,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,sub_sub_sub_cancel_right p q _⟩

def recenteredRefs (C : Refs k) : Refs k := fun i => recenteredBody (C i)

theorem centered_recentered (C : Refs k) : centeredRefs (recenteredRefs C) :=
  fun i => zero_mem_recentered (C i)

theorem blockSpace_recentered (C : Refs k) (s : Finset (Fin k)) :
    blockSpace C s = blockSpace (recenteredRefs C) s := by
  unfold blockSpace
  simp [recenteredRefs,direction_recentered]

theorem mv_recentered (C : Refs k) (K L : Body (k+2)) :
    mv C K L = mv (recenteredRefs C) K L := by
  apply polarization_of_translated
  apply List.Forall₂.cons (translated_refl _)
  apply List.Forall₂.cons (translated_refl _)
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro i h1 h2
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  refine ⟨-(C ⟨i,by simpa using h1⟩).nonempty'.choose,?_⟩
  rw [recenteredRefs,recentered_carrier,Set.singleton_add]
  simp [sub_eq_add_neg,add_comm]

/-- In an intrinsic space E, an input originally outside E was already
translated by referenceIn. An input already contained in E changes by an
intrinsic translation. -/
theorem referenceIn_recentered {K : Body n} (E : Submodule ℝ (Space n))
    (hdir : direction K ≤ E) : Translated (referenceIn E K) (referenceIn E (recenteredBody K)) := by
  classical
  have hs : (recenteredBody K).carrier ⊆ E := by
    rw [recentered_carrier]
    rintro _ ⟨p,hp,rfl⟩
    exact hdir (Submodule.subset_span ⟨p,hp,K.nonempty'.choose,K.nonempty'.choose_spec,rfl⟩)
  rw [referenceIn_of_subset E hs,recentered_carrier]
  by_cases hK : K.carrier ⊆ (E : Set _)
  · rw [referenceIn_of_subset E hK]
    let v : E := ⟨-K.nonempty'.choose, E.neg_mem (hK K.nonempty'.choose_spec)⟩
    refine ⟨v,?_⟩
    rw [Set.singleton_add]
    ext y
    constructor
    · rintro ⟨p,hp,he⟩
      refine ⟨⟨p,hK hp⟩,hp,Subtype.ext ?_⟩
      change -K.nonempty'.choose + p = y.val
      rw [← he]
      simp [sub_eq_add_neg,add_comm]
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.val,hp,by change p.val - K.nonempty'.choose = -K.nonempty'.choose + p.val; simp [sub_eq_add_neg,add_comm]⟩
  · simp only [referenceIn,if_neg hK]
    exact translated_refl _

theorem intrinsicFor_recentered (C : Refs k) (s : Finset (Fin k)) (K : Body (k+2)) :
    intrinsicFor C s (blockSpace C s) K =
      intrinsicFor (recenteredRefs C) s (blockSpace C s) K := by
  apply polarization_of_translated
  apply List.Forall₂.cons (translated_refl _)
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro j h1 h2
  simp only [List.get_eq_getElem,List.getElem_map]
  let i := (s.sort (· ≤ ·))[j]'(by simpa using h1)
  have hi : i ∈ s := (Finset.mem_sort _).mp (List.getElem_mem _)
  exact referenceIn_recentered _ (le_iSup₂_of_le i hi le_rfl)

end AFPart2.Geometry
