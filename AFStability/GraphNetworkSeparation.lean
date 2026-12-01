import AFStability.GraphPieceOwnership
import AFStability.GraphPieceParameters
import AFStability.GraphLabelledNetworks
import AFStability.GraphMarkedCoordinates

/-! Relatively open spherical arcs coming from different labelled affine
pieces do not intersect, even across different atoms. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Set
open scoped Classical
variable {n : ℕ} {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)
variable {E : Submodule ℝ (Space n)} {atoms : Finset (Dir n)} (inside : ∀ i ∈ atoms, i.val ∈ E)
variable {labels : atoms → Finset P.FaceLabel}
variable (Q : ∀ i : atoms,P.LabelledPieces Eᗮ i.val (labels i))
variable (chosen : atoms → Finset (StraightPiece n)) (sub : ∀ i, chosen i ⊆ (Q i).pieces)
variable (m : atoms → StraightPiece n → ℝ) (positive : ∀ i p, p ∈ chosen i → 0 < m i p)

local notation "N" => P.labelledNetworks inside Q chosen sub m positive

theorem labelled_interior_coordinates {ξ : Area n} {i : atoms}
    (j : ChartNetwork.PieceIndex (chosen i)) {θ : ℝ} (ht : θ ∈ Ioo 0 (((N).directions ξ).len ⟨i,j⟩)) :
    ∃ (s r : ℝ), s ∈ interior (ChartNetwork.piece _ j).domain ∧ 0 < r ∧
      (ChartNetwork.piece _ j).point s ∈ Eᗮ ∧
      (((N).directions ξ).unitArc ⟨i,j⟩ θ).val = r • (i.val.val+(ChartNetwork.piece _ j).point s) := by
  obtain ⟨t,r,lo,hi,rp,on⟩ := networkDirections_interior (N).net (fun i => i.val) _ (N).perp (N).strict i j ht
  obtain ⟨s,hs,eq⟩ := ChartNetwork.piece_interior_param (chosen i) (fun _ hp => (Q i).unit (sub i hp))
    (m i) (positive i) j t lo hi
  change (((N).net i).line j).point t = _ at eq
  exact ⟨s,r,hs,rp,eq ▸ (N).coords i j t,on.trans (by rw [eq])⟩

theorem labelled_arc_owner (ξ : Area n) (i j : (N).Ind) (s t : ℝ)
    (hs : s ∈ Ioo 0 (((N).directions ξ).len i)) (ht : t ∈ Ioo 0 (((N).directions ξ).len j))
    (same : ((N).directions ξ).unitArc i s = ((N).directions ξ).unitArc j t) : i = j := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  have fi := (N).owner ξ ⟨i,a⟩ s hs
  have fj := (N).owner ξ ⟨j,b⟩ t ht
  rw [same] at fi
  have ij : i = j := by
    by_contra hn
    have ne : i.val ≠ j.val := fun h => hn (Subtype.ext h)
    exact Set.disjoint_left.mp (sphericalFiber_disjoint E ne) fi fj
  subst j
  obtain ⟨r,c,hr,hc,rx,eq₁⟩ := P.labelled_interior_coordinates inside Q chosen sub m positive a hs
  obtain ⟨r',d,hr',_,ry,eq₂⟩ := P.labelled_interior_coordinates inside Q chosen sub m positive b ht
  have scaled := eq₁.symm.trans ((congrArg Subtype.val same).trans eq₂)
  have xeq := affine_chart_injective (inside i.val i.property) rx ry hc scaled
  have pe := (Q i).open_unique (sub i (ChartNetwork.piece_mem _ a)) (sub i (ChartNetwork.piece_mem _ b)) hr hr' xeq
  exact congrArg (Sigma.mk i) (ChartNetwork.piece_injective (chosen i) pe)

theorem labelled_cone_owner (ξ : Area n) (i j : (N).Ind) (u : Dir n)
    (hi : u ∈ openTwoCone (((N).directions ξ).sourceDir i) (((N).directions ξ).targetDir i))
    (hj : u ∈ openTwoCone (((N).directions ξ).sourceDir j) (((N).directions ξ).targetDir j)) : i = j := by
  obtain ⟨s,hs,eq⟩ := (((N).directions ξ).mem_openCone_iff_parameter i ((N).short ξ i) u).mp hi
  obtain ⟨t,ht,eq'⟩ := (((N).directions ξ).mem_openCone_iff_parameter j ((N).short ξ j) u).mp hj
  exact P.labelled_arc_owner inside Q chosen sub m positive ξ i j s t hs ht (eq.trans eq'.symm)

end AFStability.Graph.PolytopeVertices
