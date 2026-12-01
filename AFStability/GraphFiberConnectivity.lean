import AFStability.GraphComponentRigidity
import AFStability.GraphFaceIncidence

/-! Connectivity of the positive-face incidence graph from its measured
Dirichlet identity and the independent trace comparison. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry AFStability.OneBlock MeasureTheory Set Filter Topology
variable {k n : ℕ}
namespace StraightPiece

def energy (v : Space n) (z : Virtual n) : StraightPiece n → ℝ
  | .segment x d l _ => ∫ s in Ioo 0 l, deriv (fun t : ℝ => homogeneousEval z (v+(x+t•d))) s ^ 2
  | .ray x d => ∫ s in Ioi 0, deriv (fun t : ℝ => homogeneousEval z (v+(x+t•d))) s ^ 2

theorem nonempty (B : StraightPiece n) : B.carrier.Nonempty := by
  cases B with
  | segment x d l hl => exact ⟨_,⟨0,⟨le_rfl,hl⟩,rfl⟩⟩
  | ray x d => exact ⟨_,⟨(0:ℝ),(Set.mem_Ici.mpr (le_refl (0:ℝ))),rfl⟩⟩

theorem energy_of_constant (v : Space n) (z : Virtual n) (B : StraightPiece n) (c : ℝ)
    (hc : ∀ x ∈ B.carrier, homogeneousEval z (v+x) = c) : B.energy v z = 0 := by
  have onOpen {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} (hf : ∀ t ∈ s, f t = c) :
      (∫ t in s, deriv f t ^ 2) = 0 := by
    trans ∫ _ : ℝ in s, (0:ℝ)
    swap
    · simp
    apply setIntegral_congr_fun hs.measurableSet
    intro t ht
    have he : f =ᶠ[𝓝 t] fun _ => c := Filter.mem_of_superset (hs.mem_nhds ht) (fun y hy => hf y hy)
    simp [he.deriv_eq]
  cases B with
  | segment x d l hl => exact onOpen isOpen_Ioo fun t ht => hc _ ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  | ray x d => exact onOpen (s:=Ioi (0:ℝ)) isOpen_Ioi fun t ht => hc _ ⟨t,show 0 ≤ t from le_of_lt ht,rfl⟩
end StraightPiece

def pieceGraph {I : Type*} (B : I → StraightPiece n) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ((B i).carrier ∩ (B j).carrier).Nonempty
  symm _ _ h := ⟨h.1.symm,h.2.imp (fun _ hx => ⟨hx.2,hx.1⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/- The contradiction only uses zero energy for separated component indicators. -/
theorem fiber_connected_of_constant_energy {C : Refs k} (a : MaxBlock C) (hc : Critical C)
    (hp : ∀ i, isPoly (C i))
    {L : ℝ} (compare : ∀ w ∈ unchangedVirtuals C a, ∃ t ∈ blockSpace C a.val,
      absIntegral (PartI.area C (ball _)) (virtualTrace _ w - Gluing.lin _ t) ≤
        L * absIntegral (PartI.area C (subspaceBall (blockSpace C a.val))) (virtualTrace _ w))
    (atoms : Finset (Dir (k+2))) (intrinsic : ∀ u ∈ atoms, (u : Space (k+2)) ∈ blockSpace C a.val)
    (v : Dir (k+2)) (hv : v ∈ atoms) {I : Type*} [Fintype I] [Nonempty I]
    (piece : I → StraightPiece (k+2)) (rows : I → Finset (Space (k+2)))
    (perp : ∀ i, (piece i).carrier ⊆ ((blockSpace C a.val)ᗮ : Set (Space (k+2))))
    (exactCell : ∀ i x, x ∈ (blockSpace C a.val)ᗮ →
      (x ∈ (piece i).carrier ↔ rowLoss (rows i) (v.val+x) = 0))
    (supported : ∀ i, ∃ x ∈ (piece i).carrier, ∃ u ∈ supp (PartI.area C (ball _)),
      ∃ r ≥ (0:ℝ), v.val+x = r • u.val)
    (identity : ∀ z : Virtual (k+2), (∀ x ∈ (blockSpace C a.val)ᗮ, homogeneousEval z x = 0) →
      (∀ u ∈ atoms, u ≠ v → ∀ x ∈ (blockSpace C a.val)ᗮ, homogeneousEval z (u.val+x) = 0) →
      (∀ m, ∃ c : ℝ, ∀ x ∈ (piece m).carrier, homogeneousEval z (v.val+x) = c) → form C z z = 0) :
    (pieceGraph piece).Connected := by
  classical
  refine ⟨?_⟩
  intro i j
  by_contra hn
  let sel := Finset.univ.filter ((pieceGraph piece).Reachable i)
  have si : i ∈ sel := Finset.mem_filter.mpr ⟨Finset.mem_univ _,SimpleGraph.Reachable.refl _⟩
  have sj : j ∉ sel := fun h => hn (Finset.mem_filter.mp h).2
  have dis : ∀ l ∈ sel, ∀ m ∉ sel, Disjoint (piece l).carrier (piece m).carrier := by
    intro l hl m hm
    apply Set.disjoint_left.mpr
    intro x hxl hxm
    have hne : l ≠ m := fun e => hm (e ▸ hl)
    have he : (pieceGraph piece).Adj l m := ⟨hne,⟨x,hxl,hxm⟩⟩
    exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2.trans he.reachable⟩)
  obtain ⟨z,one,zero,off,equator⟩ := component_indicator _ atoms intrinsic v hv piece rows perp exactCell sel dis
  have sq := identity z equator off (fun m => by
    by_cases h : m ∈ sel
    · exact ⟨1,one m h⟩
    · exact ⟨0,zero m h⟩)
  obtain ⟨q,hq,eq⟩ := zero_trace_kernel_block a hc hp compare z sq equator
  have point (m) : ∃ x ∈ (piece m).carrier, homogeneousEval z (v.val+x) = homogeneousEval q v.val := by
    obtain ⟨x,h,u,hu,r,hr,he⟩ := supported m
    refine ⟨x,h,?_⟩
    calc
      _ = r * eval z u := by rw [he,homogeneousEval_smul _ _ hr,homogeneousEval_dir]
      _ = r * eval q u := by rw [eq u hu]
      _ = homogeneousEval q (v.val+x) := by rw [he,homogeneousEval_smul _ _ hr,homogeneousEval_dir]
      _ = _ := block_profile hq _ (perp m h)
  obtain ⟨x,hx,hxq⟩ := point i
  obtain ⟨y,hy,hyq⟩ := point j
  linarith only [hxq,hyq,one i si x hx,zero j sj y hy]

/-- The measured identity is needed only for a virtual body vanishing on the
other fibers and the equator. Its right side is the actual sum of Dirichlet
integrals on the selected fiber. The support input says its pieces have
positive ambient mixed-area density. Every other step, including the
separating virtual body and polytopal equality, is proved here. -/
theorem fiber_connected {C : Refs k} (a : MaxBlock C) (hc : Critical C)
    (hp : ∀ i, isPoly (C i))
    {L : ℝ} (compare : ∀ w ∈ unchangedVirtuals C a, ∃ t ∈ blockSpace C a.val,
      absIntegral (PartI.area C (ball _)) (virtualTrace _ w - Gluing.lin _ t) ≤
        L * absIntegral (PartI.area C (subspaceBall (blockSpace C a.val))) (virtualTrace _ w))
    (atoms : Finset (Dir (k+2))) (intrinsic : ∀ u ∈ atoms, (u : Space (k+2)) ∈ blockSpace C a.val)
    (v : Dir (k+2)) (hv : v ∈ atoms) {I : Type*} [Fintype I] [Nonempty I]
    (piece : I → StraightPiece (k+2)) (rows : I → Finset (Space (k+2)))
    (perp : ∀ i, (piece i).carrier ⊆ ((blockSpace C a.val)ᗮ : Set (Space (k+2))))
    (exactCell : ∀ i x, x ∈ (blockSpace C a.val)ᗮ →
      (x ∈ (piece i).carrier ↔ rowLoss (rows i) (v.val+x) = 0))
    (supported : ∀ i x, x ∈ (piece i).carrier → ∃ u ∈ supp (PartI.area C (ball _)),
      ∃ r ≥ (0:ℝ), v.val+x = r • u.val)
    (weight : I → ℝ)
    (identity : ∀ z : Virtual (k+2), (∀ x ∈ (blockSpace C a.val)ᗮ, homogeneousEval z x = 0) →
      (∀ u ∈ atoms, u ≠ v → ∀ x ∈ (blockSpace C a.val)ᗮ, homogeneousEval z (u.val+x) = 0) →
      -(k+2 : ℝ)*form C z z = ∑ i, weight i * (piece i).energy v.val z) :
    (pieceGraph piece).Connected := by
  refine fiber_connected_of_constant_energy a hc hp compare atoms intrinsic v hv piece rows perp exactCell ?_ ?_
  · intro i
    obtain ⟨x,hx⟩ := (piece i).nonempty
    exact ⟨x,hx,supported i x hx⟩
  intro z equator off constant
  have en (m) : (piece m).energy v.val z = 0 := by
    obtain ⟨c,hc⟩ := constant m; exact (piece m).energy_of_constant _ _ c hc
  have sq := identity z equator off
  simp only [en,mul_zero,Finset.sum_const_zero] at sq
  exact (mul_eq_zero.mp sq).resolve_left (neg_ne_zero.mpr (by positivity))

end AFStability.Graph
