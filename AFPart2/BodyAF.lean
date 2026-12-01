import AFPart2.Perturbation
import AFPart2.Symmetry

/-! # Ordinary body AF on the free space of virtual bodies

The starting assumptions concern only genuine convex bodies. For the
polarized-volume definition, the classical remaining inputs here are
Minkowski additivity, positive homogeneity, and ordinary AF. -/

noncomputable section
namespace AFPart2.Geometry

private theorem single_eq_smul_atom {n : ℕ} (K : Body n) (a : ℝ) :
    Finsupp.single K a = a • atom K := by simp [atom]

private theorem ext_on_atoms {n : ℕ} {u v : Virtual n →ₗ[ℝ] ℝ}
    (h : ∀ K, u (atom K) = v (atom K)) : u = v := by
  apply Finsupp.lhom_ext
  intro K a
  simp only [single_eq_smul_atom, map_smul, h]

private theorem free_generates {n : ℕ} (P : Set (Virtual n))
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hsmul : ∀ (t : ℝ), 0 < t → ∀ x ∈ P, t • x ∈ P)
    (hbase : ∀ K : Body n, atom K ∈ P) (g : Virtual n) :
    ∃ x ∈ P, ∃ y ∈ P, g = x - y := by
  let w := atom (0 : Body n)
  have hw : w ∈ P := hbase 0
  induction g using Finsupp.induction_linear with
  | zero => exact ⟨w, hw, w, hw, (sub_self _).symm⟩
  | add f g hf hg =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hf
    obtain ⟨c,hc,d,hd,rfl⟩ := hg
    exact ⟨_, hadd _ ha _ hc, _, hadd _ hb _ hd, by abel⟩
  | single K t =>
    rw [single_eq_smul_atom]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine ⟨w, hw, w + (-t) • atom K, hadd _ hw _ (hsmul _ (neg_pos.mpr ht) _ (hbase K)), ?_⟩
      rw [neg_smul]
      abel
    · exact ⟨w, hw, w, hw, by simp⟩
    · exact ⟨w+t•atom K, hadd _ hw _ (hsmul _ ht _ (hbase K)), w, hw, by abel⟩

/-- The primitive form used throughout Part II on *all* formal virtual
bodies. Every mixed-volume hypothesis is tested just on genuine bodies. -/
theorem primitive_of_body_AF {k : ℕ} (C : Refs k) (T : Body (k+2))
    (hadd : ∀ X Y Z, mv C (X+Y) Z = mv C X Z + mv C Y Z)
    (hsmul : ∀ (t : ℝ), 0 < t → ∀ X Z, mv C (t • X) Z = t*mv C X Z)
    (hAF : ∀ X Y, mv C X X * mv C Y Y ≤ (mv C X Y)^2)
    (hT : 0 < mv C T T) : primitiveNonpos (form C) (atom T) := by
  let P : Set (Virtual (k+2)) := {f | ∃ X, form C f = form C (atom X)}
  have hbase (X : Body (k+2)) : atom X ∈ P := ⟨X,rfl⟩
  have addP (f : Virtual (k+2)) (hf : f ∈ P) (g : Virtual (k+2)) (hg : g ∈ P) :
      f+g ∈ P := by
    obtain ⟨X,hX⟩ := hf
    obtain ⟨Y,hY⟩ := hg
    refine ⟨X+Y, ext_on_atoms (fun Z => ?_)⟩
    simp [hX, hY, hadd]
  have smulP (t : ℝ) (ht : 0 < t) (f : Virtual (k+2)) (hf : f ∈ P) : t • f ∈ P := by
    obtain ⟨X,hX⟩ := hf
    refine ⟨t•X, ext_on_atoms (fun Z => ?_)⟩
    simp [hX, hsmul t ht]
  have pair {f g : Virtual (k+2)} {X Y : Body (k+2)}
      (hX : form C f = form C (atom X)) (hY : form C g = form C (atom Y)) :
      form C f g = mv C X Y := by
    rw [hX, form_symm C (atom X) g, hY, form_symm C, form_atom]
  apply primitiveNonpos_of_cone_af _ (form_symm C) P addP smulP _ (free_generates P addP smulP hbase)
    (hbase T) (by simpa using hT)
  rintro f ⟨X,hX⟩ g ⟨Y,hY⟩
  rw [pair hX hX, pair hY hY, pair hX hY]
  exact hAF X Y

end AFPart2.Geometry
