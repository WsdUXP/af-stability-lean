import AFStability.GraphAffineBalance

/-! Isolating one affine vertex in the global spherical Kirchhoff sum.
A bounded edge supplies two ends, an outward ray supplies only its initial end. -/
noncomputable section
namespace AFStability.Graph.ChartNetwork
open AFPart2.Geometry
variable {n : ℕ} {I J V : Type*} {S R : J → Type*}
  [Fintype I] [Fintype J] [∀ i, Fintype (S i)] [∀ i, Fintype (R i)] [DecidableEq V]

theorem local_flux_of_centered (i₀ : J) (G : ChartNetwork n V (S i₀) (R i₀)) (j : V)
    (v : Dir n) (m : ℝ) (hm : m≠0)
    (flux : I ⊕ (Σ i, S i ⊕ R i) → Space n) (centered : ∑ q, flux q = 0)
    (equator : ∀ i, flux (.inl i) = 0)
    (other : ∀ i, i≠i₀ → ∀ e, flux (.inr ⟨i,e⟩) = 0)
    (self : ∀ e, flux (.inr ⟨i₀,e⟩) = m •
      ((if G.start e=j then (G.weight e * (G.line e).width) • G.outgoingSpherical v (.inl e) else 0) +
        Sum.elim (fun s => if G.finish s=j then (G.weight (.inl s)*(G.line (.inl s)).width) •
          G.outgoingSpherical v (.inr s) else 0) (fun _ => 0) e)) :
    ∑ h ∈ Finset.univ.filter (fun h => G.vertex h=j),
      (G.weight (edge h) * (G.line (edge h)).width) • G.outgoingSpherical v h = 0 := by
  classical
  have reduced : (∑ e : S i₀ ⊕ R i₀, flux (.inr ⟨i₀,e⟩)) = 0 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma] at centered
    simp only [equator,Finset.sum_const_zero,zero_add] at centered
    rw [Finset.sum_eq_single i₀ (fun i _ h => by simp [other i h]) (by simp)] at centered
    exact centered
  let src (e : S i₀ ⊕ R i₀) := if G.start e=j then
    (G.weight e*(G.line e).width) • G.outgoingSpherical v (.inl e) else 0
  let dst (s : S i₀) := if G.finish s=j then
    (G.weight (.inl s)*(G.line (.inl s)).width) • G.outgoingSpherical v (.inr s) else 0
  have scaled : m • (∑ e : S i₀ ⊕ R i₀, (src e + Sum.elim dst (fun _ => 0) e)) = 0 := by
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun e _ => (self e).symm).trans reduced
  have local' := (smul_eq_zero.mp scaled).resolve_left hm
  rw [Finset.sum_add_distrib,Fintype.sum_sum_type (Sum.elim dst (fun _ => 0))] at local'
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero] at local'
  rw [Finset.sum_filter,Fintype.sum_sum_type]
  exact local'

end AFStability.Graph.ChartNetwork
