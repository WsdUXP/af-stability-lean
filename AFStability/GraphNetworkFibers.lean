import AFStability.GraphActualNetworks
import AFStability.GraphArcInteriors

/-! Filtering the global edge directions by their known intrinsic atoms.
Each fiber's actual measure is recovered, all finite edge origins obey
the same endpoint radius, and partial-edge energy is available almost
everywhere up to the open endpoints of unbounded chart rays. -/
noncomputable section
namespace AFStability.Graph.AffineFiberNetworks
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {n k : ℕ} {E : Submodule ℝ (Space n)} {atoms : Finset (Dir n)} (N : AffineFiberNetworks E atoms)
variable {I : Type*} [Fintype I]

def selected (i : atoms) : Finset (I ⊕ N.Ind) := by
  classical
  exact Finset.univ.filter (fun q => q.elim (fun _ => False) (fun u => u.1 = i))

def fiberArcs (Q : Directions n I) (ξ : Area n) (i : atoms) : Directions n (I ⊕ N.Ind) :=
  (Q.append (N.directions ξ)).keepArcs (N.selected i)

omit [Fintype I] in
theorem whole_nonneg (Q : Directions n I) (pos : ∀ j, 0 ≤ Q.weight j) (ξ : Area n)
    (j : I ⊕ N.Ind) : 0 ≤ (Q.append (N.directions ξ)).weight j := by
  cases j with
  | inl j => exact pos j
  | inr j => exact N.positive ξ j

theorem fiber_nonneg (Q : Directions n I) (pos : ∀ j, 0 ≤ Q.weight j) (ξ : Area n) (i : atoms) (j : I ⊕ N.Ind) :
    0 ≤ (N.fiberArcs Q ξ i).weight j := by
  classical
  change 0 ≤ (if j ∈ N.selected i then (Q.append (N.directions ξ)).weight j else 0)
  split
  · exact N.whole_nonneg Q pos ξ j
  · exact le_rfl

theorem index_of_positive (Q : Directions n I) (ξ : Area n) (i : atoms) (j : I ⊕ N.Ind)
    (h : 0 < (N.fiberArcs Q ξ i).weight j) : ∃ s : N.S i ⊕ N.R i, j = Sum.inr ⟨i,s⟩ := by
  classical
  have kept : j ∈ N.selected i := by
    by_contra hn
    change 0 < (if j ∈ N.selected i then _ else 0) at h
    simp [hn] at h
  cases j with
  | inl j => simp [selected] at kept
  | inr j =>
    rcases j with ⟨j,s⟩
    have eq : j = i := by simpa [selected] using kept
    subst j
    exact ⟨s,rfl⟩

theorem in_fiber_iff (Q : Directions n I) (equator : ∀ j t, (Q.unitArc j t).val ∈ Eᗮ)
    (ξ : Area n) (i : atoms) (j : I ⊕ N.Ind) (s : ℝ)
    (inside : s ∈ Ioo 0 ((Q.append (N.directions ξ)).len j)) :
    (Q.append (N.directions ξ)).unitArc j s ∈ sphericalFiber E i.val ↔ j ∈ N.selected i := by
  classical
  cases j with
  | inl j =>
    have off := Set.disjoint_left.mp (equator_disjoint_fiber E i.val) (show Q.unitArc j s ∈ sphericalEquator E from equator j s)
    simpa [selected] using off
  | inr q =>
    have self := N.owner ξ q s inside
    by_cases h : q.1 = i
    · subst i
      simpa [selected] using self
    · have off := Set.disjoint_left.mp (sphericalFiber_disjoint E (fun eq => h (Subtype.ext eq))) self
      simpa [selected,h] using off

variable {E' : Submodule ℝ (Space (k+2))} {atoms' : Finset (Dir (k+2))} (F : AffineFiberNetworks E' atoms')

theorem density (Q : Directions (k+2) I) (pos : ∀ j, 0 ≤ Q.weight j) (eqt : ∀ j t, (Q.unitArc j t).val ∈ E'ᗮ)
    (ξ μ : Area (k+2)) (measure : (μ : Measure _) = (Q.append (F.directions ξ)).arcMeasure) (i : atoms') :
    ((μ.restrict (sphericalFiber E' i.val)) : Measure _) = (F.fiberArcs Q ξ i).arcMeasure := by
  apply (Q.append (F.directions ξ)).restrict_to_fiber (F.selected i) E' i.val μ measure (F.whole_nonneg Q pos ξ)
  intro j hp
  rw [←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=0) (b:=(Q.append (F.directions ξ)).len j))]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => F.in_fiber_iff Q eqt ξ i j s hs

theorem partial_coordinates (Q : Directions (k+2) I) (pos : ∀ j, 0 ≤ Q.weight j) (ξ μ : Area (k+2))
    (i : atoms') (measure : ((μ.restrict (sphericalFiber E' i.val)) : Measure _) = (F.fiberArcs Q ξ i).arcMeasure) :
    ∀ᵐ u : Dir (k+2) ∂((μ.restrict (sphericalFiber E' i.val)) : Measure _),
      ∃ (j : F.S i ⊕ F.R i) (t : ℝ), (F.net i).lo j ≤ t ∧ (∀ s,j=.inl s → t≤(F.net i).hi s) ∧
        ((F.net i).line j).point t ∈ E'ᗮ ∧
        Real.sqrt (1+‖((F.net i).line j).point t‖^2) • u.val = i.val.val+((F.net i).line j).point t := by
  rw [measure]
  filter_upwards [(F.fiberArcs Q ξ i).ae_positive_interiors (F.fiber_nonneg Q pos ξ i)] with u h
  obtain ⟨j,hj,s,hs,rfl⟩ := h
  obtain ⟨j,rfl⟩ := F.index_of_positive Q ξ i _ hj
  obtain ⟨t,r,lo,hi,hr,coord⟩ := networkDirections_interior F.net (fun i => i.val) (fun i => (ξ : Measure _).real {i.val}) F.perp F.strict i j hs
  exact ⟨j,t,lo.le,fun s h => (hi s h).le,F.coords _ _ _,normalization (F.inside _ i.property) (F.coords _ _ _) hr coord⟩

theorem bounded_mass {T : Refs k} (a : MaxBlock T) (spaces : blockSpace T a.val = E')
    (Q : Directions (k+2) I) (pos : ∀ j, 0 ≤ Q.weight j) (ξ : Area (k+2))
    (hi : IsIntrinsicArea T a.val E' ξ) (hξ : 0 < (ξ.mass : ℝ)) (covers : ∀ i ∈ supp ξ, i ∈ atoms')
    (X : Body (k+2)) (i : atoms') (measure : (((PartI.area T X).restrict (sphericalFiber E' i.val)) :
        Measure _) = (F.fiberArcs Q ξ i).arcMeasure) (R : ℝ) (rad : ∀ j, ‖(F.net i).pos j‖ ≤ R) :
    (((PartI.area T X).restrict (sphericalFiber E' i.val)) : Measure (Dir (k+2))).real univ ≤
      (2*Real.sqrt (1+R^2)*((k+2:ℕ):ℝ)*mv T (subspaceBall E') X / (ξ.mass:ℝ))*(ξ : Measure _).real {i.val} := by
  subst E'
  apply chart_mass_of_bounded_endpoints (F.fiberArcs Q ξ i) a hi hξ atoms' F.inside covers X i.val i.property measure
    (F.fiber_nonneg Q pos ξ i) _ R
  · intro j hp
    obtain ⟨j,rfl⟩ := F.index_of_positive Q ξ i j hp
    let x := (F.net i).pos ((F.net i).start j)
    exact ⟨x,(F.start_coords ξ ⟨i,j⟩).1,rad _,Or.inl (F.start_coords ξ ⟨i,j⟩).2⟩
  · intro j hp
    obtain ⟨j,rfl⟩ := F.index_of_positive Q ξ i j hp
    exact F.short ξ ⟨i,j⟩

end AFStability.Graph.AffineFiberNetworks
