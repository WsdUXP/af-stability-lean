import AFStability.GraphNetworkEndpointFlux
import AFStability.GraphFluxGrouping
import AFStability.GraphPositiveNetworks

/-! The global mixed-volume refinement already forces the actual positive
affine chart networks to be balanced at each finite vertex. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
open scoped Classical
variable {k m : ℕ} {E : Submodule ℝ (Space (k+2))} {atoms : Finset (Dir (k+2))} {I : Type*} [Fintype I]

theorem AffineFiberNetworks.balanced_of_refinements (N : AffineFiberNetworks E atoms)
    (inject : ∀ i, Function.Injective (N.net i).pos) (inW : ∀ i j, (N.net i).pos j∈Eᗮ)
    (T : Refs k) (Q : Directions (k+2) I) (orth : ∀j t,(Q.unitArc j t).val∈Eᗮ) (ξ : Area (k+2))
    (realized : (Q.append (N.directions ξ)).PolyhedralRefinements T) (i : atoms) (mass : 0 < (ξ : Measure _).real {i.val}) :
    (N.net i).Balanced := by
  let A := Q.append (N.directions ξ)
  apply (N.net i).balanced_of_spherical i.val (N.perp.origin i) (N.perp.axis i)
  intro j
  let u := N.vertexDir inW i j
  exact ChartNetwork.local_flux_of_centered i (N.net i) j i.val _ mass.ne'
    (A.endpointFlux u) (A.endpoint_centered T realized u) (N.flux_equator inW Q orth i j)
    (N.flux_other inW ξ i j) (N.flux_self inW inject ξ i j)

theorem PolytopeVertices.positiveNetworks_balanced {C : Fin m → Body (k+2)} (P : PolytopeVertices C)
    (inside : ∀ i∈atoms,i.val∈E) (a : Finset (Fin k)) (T : Refs k)
    (Q : Directions (k+2) I) (orth : ∀j t,(Q.unitArc j t).val∈Eᗮ) (ξ : Area (k+2))
    (realized : (Q.append ((P.positiveNetworks inside a).directions ξ)).PolyhedralRefinements T)
    (i : atoms) (mass : 0 < (ξ : Measure _).real {i.val}) : ((P.positiveNetworks inside a).net i).Balanced := by
  let N := P.positiveNetworks inside a
  apply N.balanced_of_refinements _ _ T Q orth ξ realized i mass
  · intro l;exact Subtype.val_injective
  · intro l j
    have covered : ∀ w, ∃ e, (N.net l).touches e w :=
      ChartNetwork.fromPieces_covered (P.weightedPieces E l.val)
        (fun p h => (P.allOneFaces Eᗮ l.val).unit (((P.weighted_mem _ _ _).mp h).1))
        (fun p => p.actualWeight Eᗮ C l.val / PolytopeVertices.chartBinomial a)
        (fun p h => div_pos ((P.weighted_mem _ _ _).mp h).2 (PolytopeVertices.chartBinomial_pos a))
    obtain ⟨e,he⟩ := covered j
    cases e with
    | inl s =>
      rcases he with h|h
      · rw [h,←(N.net l).initial];exact N.coords _ _ _
      · rw [h,←(N.net l).final];exact N.coords _ _ _
    | inr r =>
      change j=(N.net l).start (.inr r) at he
      rw [he,←(N.net l).initial];exact N.coords _ _ _
end AFStability.Graph
