import AFStability.GraphNetworkBounds
import AFStability.GraphFiberPartition
import AFStability.GraphTraceEstimate

/-! Construction of the local measured charts using actual restricted
mixed area, intrinsic singleton masses and Euclidean network energies. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Graph Set MeasureTheory
variable {k n : ℕ}

theorem finite_atom_mass_le (μ : Area n) (atoms : Finset (Dir n)) :
    ∑ i : atoms, (μ : Measure (Dir n)).real {i.val} ≤ (μ.mass : ℝ) := by
  classical
  have hd : Pairwise (Function.onFun Disjoint (fun i : atoms => ({i.val} : Set (Dir n)))) := by
    intro i j h
    exact Set.disjoint_singleton.mpr (fun z => h (Subtype.ext z))
  rw [←measureReal_iUnion_fintype hd (fun _ => measurableSet_singleton _)]
  exact measureReal_mono (subset_univ _)

/-- Analytic data are fixed by the network: vertex graph, chord energies,
partial ray energies, and the total intrinsic mass. Restriction, coverage and
orthogonal chart coordinates are on the ambient mixed area measure. -/
def MeasuredCharts.ofNetworks {T : Refs k} (a : MaxBlock T) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea T a.val (blockSpace T a.val) ξ) (X : Body (k+2))
    (atoms : Finset (Dir (k+2))) (inside : ∀ i ∈ atoms, i.val ∈ blockSpace T a.val)
    (covers : ∀ i ∈ supp ξ, i ∈ atoms) (c : ChartConstants) (z : Virtual (k+2)) (δ : ℝ)
    {V S R : atoms → Type*} [∀ i,Fintype (V i)] [∀ i,Fintype (S i)] [∀ i,Fintype (R i)]
    (G : ∀ i, ChartNetwork (k+2) (V i) (S i) (R i))
    (num : ∀ i, Fintype.card (V i) ≤ c.vertices) (connected : ∀ i, (G i).vertices.Connected)
    (rad : ∀ i j, ‖(G i).pos j‖ ≤ c.radius) (lower : ∀ i e, c.weight ≤ (G i).weight e)
    (zero : ∀ i (r : R i), homogeneousEval z ((G i).line (.inr r)).axis = 0)
    (total : (ξ.mass : ℝ) ≤ c.total)
    (mass : ∀ i : atoms, (((PartI.area T X).restrict (sphericalFiber (blockSpace T a.val) i.val)) :
        Measure (Dir (k+2))).real univ ≤ c.mass * (ξ : Measure _).real {i.val})
    (equator : absIntegral ((PartI.area T X).restrict (sphericalEquator (blockSpace T a.val))) (virtualTrace _ z) ≤
      c.equator * Real.sqrt δ)
    (energy : (∑ i : atoms,(ξ : Measure _).real {i.val} * (G i).dirichlet i.val.val z) ≤ c.energy*δ)
    (loc : ∀ i : atoms, ∀ᵐ u : Dir (k+2) ∂(((PartI.area T X).restrict (sphericalFiber (blockSpace T a.val) i.val)) : Measure _),
      ∃ (j : S i ⊕ R i) (t : ℝ), (G i).lo j ≤ t ∧ (∀ s, j = .inl s → t ≤ (G i).hi s) ∧
        ((G i).line j).point t ∈ (blockSpace T a.val)ᗮ ∧
        Real.sqrt (1+‖((G i).line j).point t‖^2) • u.val = i.val.val+((G i).line j).point t) :
    MeasuredCharts c (blockSpace T a.val) (PartI.area T X) z δ := by
  classical
  let e (i : atoms) := (Fintype.equivFin (V i)).symm
  exact {
    atoms := atoms
    intrinsic := inside
    weight := fun i => (ξ : Measure _).real {i.val}
    energy := fun i => (G i).dirichlet i.val.val z
    nonneg_weight := fun _ => ENNReal.toReal_nonneg
    nonneg_energy := fun i => (G i).dirichlet_nonneg _ _
    total_mass := (finite_atom_mass_le ξ atoms).trans total
    chart_energy := energy
    part := fun i => (PartI.area T X).restrict (sphericalFiber (blockSpace T a.val) i.val)
    equatorial := (PartI.area T X).restrict (sphericalEquator (blockSpace T a.val))
    decompose := fiber_partition a hi atoms inside covers X
    equator_support := ae_equator_location _ _
    equator_bound := equator
    chart_mass := mass
    size := fun i => Fintype.card (V i)
    size_le := num
    graph := fun i => (G i).vertices.comap (e i).toEmbedding
    connected := fun i => (SimpleGraph.Iso.comap (e i) (G i).vertices).connected_iff.mpr (connected i)
    anchor := fun i => (e i).symm (connected i).nonempty.some
    vertex := fun i j => (G i).pos (e i j)
    radius_bound := fun i j => rad i (e i j)
    edge := fun i _ _ h => (G i).adjacent_energy _ _ (lower i) (SimpleGraph.comap_adj.mp h)
    location := fun i => (loc i).mono fun u hu => by
      obtain ⟨j,t,lo,hi,hx,hcoord⟩ := hu
      refine ⟨(e i).symm ((G i).start j),((G i).line j).point t,hx,hcoord,?_⟩
      rw [(e i).apply_symm_apply]
      exact (G i).partial_energy i.val.val z (lower i) (zero i) j lo hi
  }

end AFStability.OneBlock
