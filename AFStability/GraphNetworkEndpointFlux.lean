import AFStability.GraphNetworkEndCoordinates

/-! Identification of the global endpoint flux at a finite chart vertex.
The equatorial arcs and all other fibers contribute zero there. -/
noncomputable section
namespace AFStability.Graph.AffineFiberNetworks
open AFPart2 AFPart2.Geometry Set MeasureTheory ChartNetwork
open scoped Classical
variable {n : ℕ} {E : Submodule ℝ (Space n)} {atoms : Finset (Dir n)} (N : AffineFiberNetworks E atoms)
variable {I : Type*}

theorem flux_equator (inW : ∀ i j, (N.net i).pos j ∈ Eᗮ) (Q : Directions n I)
    (orth : ∀e t,(Q.unitArc e t).val∈Eᗮ) (i : atoms) (v : N.V i) (j : I) :
    Q.endpointFlux (N.vertexDir inW i v) j = 0 := by
  have ne (t) : Q.unitArc j t ≠ N.vertexDir inW i v := by
    intro h
    exact Set.disjoint_left.mp (equator_disjoint_fiber E i.val) (orth j t) (h ▸ N.vertex_fiber inW i v)
  simp [Directions.endpointFlux,ne]

theorem flux_other (inW : ∀ i j, (N.net i).pos j ∈ Eᗮ) (ξ : Area n)
    (i : atoms) (v : N.V i) (l : atoms) (diff : l≠i) (e : N.S l ⊕ N.R l) :
    (N.directions ξ).endpointFlux (N.vertexDir inW i v) ⟨l,e⟩ = 0 := by
  let B := N.directions ξ
  let u := N.vertexDir inW i v
  have start : B.unitArc ⟨l,e⟩ 0 ≠ u := by rw [N.start_vertex inW];exact N.vertex_ne inW diff _ _
  have finish : B.unitArc ⟨l,e⟩ (B.len ⟨l,e⟩) ≠ u := by
    cases e with
    | inl s => rw [N.finish_vertex inW];exact N.vertex_ne inW diff _ _
    | inr r =>
      intro h
      exact Set.disjoint_left.mp (equator_disjoint_fiber E i.val) (N.ray_equator ξ l r) (h ▸ N.vertex_fiber inW i v)
  show B.endpointFlux u ⟨l,e⟩=0
  simp [Directions.endpointFlux,start,finish]

theorem flux_self (inW : ∀ i j, (N.net i).pos j ∈ Eᗮ) (inject : ∀ i, Function.Injective (N.net i).pos)
    (ξ : Area n) (i : atoms) (v : N.V i) (e : N.S i ⊕ N.R i) :
    let G := N.net i
    (N.directions ξ).endpointFlux (N.vertexDir inW i v) ⟨i,e⟩ = (ξ : Measure _).real {i.val} •
      ((if G.start e = v then (G.weight e * (G.line e).width) • G.outgoingSpherical i.val (.inl e) else 0) +
        e.elim (fun s => if G.finish s = v then (G.weight (.inl s) * (G.line (.inl s)).width) •
          G.outgoingSpherical i.val (.inr s) else 0) (fun _ => 0)) := by
  let B := N.directions ξ
  let G := N.net i
  let u := N.vertexDir inW i v
  let m := (ξ : Measure _).real {i.val}
  have start (e : N.S i ⊕ N.R i) : B.unitArc ⟨i,e⟩ 0 = u ↔ G.start e=v := by
    rw [N.start_vertex inW];exact N.vertex_eq inW inject _ _ _
  have weight (e : N.S i ⊕ N.R i) : B.weight ⟨i,e⟩ = m*(G.weight e*(G.line e).width) := rfl
  have tang (e : N.S i ⊕ N.R i) : B.tangent ⟨i,e⟩ = G.outgoingSpherical i.val (.inl e) := rfl
  have last (s : N.S i) : B.unitArc ⟨i,.inl s⟩ (B.len ⟨i,.inl s⟩) = u ↔ G.finish s=v := by
    rw [N.finish_vertex inW];exact N.vertex_eq inW inject _ _ _
  have vel (s : N.S i) : B.velocity ⟨i,.inl s⟩ (B.len ⟨i,.inl s⟩) = -G.outgoingSpherical i.val (.inr s) := by
    rw [N.finish_velocity]
    simp [ChartNetwork.outgoingSpherical,ChartNetwork.finalAngle,G]
  have infinity (r : N.R i) : B.unitArc ⟨i,.inr r⟩ (B.len ⟨i,.inr r⟩) ≠ u := by
    intro h
    exact Set.disjoint_left.mp (equator_disjoint_fiber E i.val) (N.ray_equator ξ i r) (h ▸ N.vertex_fiber inW i v)
  dsimp only
  change B.endpointFlux u ⟨i,e⟩ = m • _
  cases e with
  | inl s =>
    by_cases h : G.start (.inl s)=v <;> by_cases f : G.finish s=v <;>
      simp only [Directions.endpointFlux,start,last,weight,tang,vel,G,Sum.elim_inl] at * <;>
      simp [h,f,smul_add,mul_smul]
  | inr r =>
    by_cases h : G.start (.inr r)=v <;>
      simp only [Directions.endpointFlux,start,infinity,weight,tang,G,Sum.elim_inr] at * <;>
      simp [h,mul_smul]
end AFStability.Graph.AffineFiberNetworks
