import AFStability.GraphNetworkComponentEnergy
import AFStability.GraphArcSupport
import AFStability.OneBlockTraceComparison

/-! Connectivity of the realized positive affine networks over the atoms of
a polytopal intrinsic mixed-area measure. -/
noncomputable section
namespace AFStability.Graph.AffineFiberNetworks
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k : ℕ} {E : Submodule ℝ (Space (k+2))} {atoms : Finset (Dir (k+2))}
variable (N : AffineFiberNetworks E atoms) {I : Type*} [Fintype I]

theorem nonempty_of_atom {T : Refs k} (b : MaxBlock T) (hc : Critical T) (space : blockSpace T b.val = E)
    (Q : Directions (k+2) I) (pos : ∀ j, 0 ≤ Q.weight j) (equator : ∀ j t, (Q.unitArc j t).val ∈ Eᗮ)
    (ξ : Area (k+2)) (intrinsic : IsIntrinsicArea T b.val E ξ) (covers : ∀ v∈supp ξ, v∈atoms)
    (realized : (Q.append (N.directions ξ)).PolyhedralRefinements T)
    (i : atoms) (mass : 0 < (ξ : Measure _).real {i.val}) : Nonempty (N.S i ⊕ N.R i) := by
  subst E
  let μ := PartI.area T (ball _)
  let A := Q.append (N.directions ξ)
  have measure := A.ball_area_eq T realized (PartI.exists_area T) (N.whole_nonneg Q pos ξ) μ (PartI.area_spec _ _)
  have h := N.partial_coordinates Q pos ξ μ i (N.density Q pos equator ξ μ measure i)
  by_contra hn
  have empty : ∀ᵐ (_ : Dir (k+2)) ∂((μ.restrict (sphericalFiber (blockSpace T b.val) i.val)) : Measure _), False :=
    h.mono (fun _ hx => hn ⟨hx.choose⟩)
  have integral := projected_fiber_mass_normalized b intrinsic atoms N.inside covers (ball _) i.val i.property
  have null : (∫ u : Dir (k+2), ‖(blockSpace T b.val).starProjection u.val‖
      ∂((μ.restrict (sphericalFiber (blockSpace T b.val) i.val)) : Measure _)) = 0 :=
    integral_eq_zero_of_ae (empty.mono fun _ hf => hf.elim)
  have positive : 0 < mv T (subspaceBall (blockSpace T b.val)) (ball _) := by
    have h' := (blockBall_tests_of_spaces (T:=T) hc (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)).2.2 b
    simpa [criticalBall] using h'
  dsimp only at integral
  rw [null,mul_zero] at integral
  exact (ne_of_gt (mul_pos (mul_pos (by positivity) positive) mass)) integral.symm

theorem connected_pieces [∀ i, DecidableEq (N.V i)] {T : Refs k} (b : MaxBlock T) (hc : Critical T)
    (poly : ∀ j, isPoly (T j)) (space : blockSpace T b.val = E)
    (Q : Directions (k+2) I) (pos : ∀ j, 0 ≤ Q.weight j) (equator : ∀ j t, (Q.unitArc j t).val ∈ Eᗮ)
    (ξ : Area (k+2)) (intrinsic : IsIntrinsicArea T b.val E ξ) (covers : ∀ v∈supp ξ, v∈atoms)
    (realized : (Q.append (N.directions ξ)).PolyhedralRefinements T) (balance : ∀ i, (N.net i).Balanced)
    (i : atoms) (mass : 0 < (ξ : Measure _).real {i.val}) : (pieceGraph (N.net i).straight).Connected := by
  subst E
  classical
  let A := Q.append (N.directions ξ)
  let G := N.net i
  haveI : Nonempty (N.S i ⊕ N.R i) := N.nonempty_of_atom b hc rfl Q pos equator ξ intrinsic covers realized i mass
  have unit (j) : ‖(G.straight j).axis‖ = 1 := by cases j <;> exact ChartLine.unit _
  choose rows exactCell using fun j => (G.straight j).homogeneous_rows (unit j) i.val
  obtain ⟨L,_,compare⟩ := OneBlock.one_block_trace_comparison hc b
  refine fiber_connected_of_constant_energy b hc poly compare atoms N.inside i.val i.property G.straight rows
    (N.straight_perp i) (fun j x hx => exactCell j x (((blockSpace T b.val).mem_orthogonal _).mp hx _ (N.inside _ i.property)))
    ?_ ?_
  · intro j
    let u := A.unitArc (.inr ⟨i,j⟩) 0
    have weight : 0 < A.weight (.inr ⟨i,j⟩) :=
      mul_pos mass (mul_pos (G.weight_pos j) (ChartLine.width_pos _))
    have hu := A.positive_arc_supported (.inr ⟨i,j⟩) weight 0 ⟨le_rfl,(A.lengthPos _).le⟩
    have measure := A.ball_area_eq T realized (PartI.exists_area T) (N.whole_nonneg Q pos ξ) _ (PartI.area_spec _ _)
    rw [←measure] at hu
    refine ⟨G.pos (G.start j),G.straight_start j,u,hu,Real.sqrt (1+‖G.pos (G.start j)‖^2),Real.sqrt_nonneg _,?_⟩
    have hu0 : u.val = (N.directions ξ).start ⟨i,j⟩ := by
      change circle _ _ 0 = _;simp [circle,A,Directions.append]
    rw [hu0];exact (N.start_coords ξ ⟨i,j⟩).2.symm
  · intro z zero off constant
    apply N.form_eq_zero_of_constant T Q equator ξ realized balance z zero
    intro l e
    by_cases h : l=i
    · subst l;exact constant e
    · exact ⟨0,fun x hx => off l.val l.property (fun h' => h (Subtype.ext h')) x (N.straight_perp _ _ hx)⟩

end AFStability.Graph.AffineFiberNetworks
