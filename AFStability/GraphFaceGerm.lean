import AFStability.GraphEdgeAtoms
import AFStability.GraphFacePatterns

/-! All exposed faces, including lower-dimensional ones, stabilize under
a small positive rotation from a fixed normal towards a fixed tangent.
This identifies arbitrary tangent atoms before incidence is known. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set Filter Topology
variable {n : ℕ}

def angularDirection (u : Dir n) (a : TangentDir u) (t : ℝ) : Dir n :=
  ⟨circle u.val a.val.val t,by
    simp only [Metric.mem_sphere,dist_zero_right]
    exact circle_norm u.val a.val.val (by simp) (show ‖a.val‖ = 1 by simp)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.val.property) _⟩

theorem exposed_face_germ (K : Body n) (poly : isPoly K) (u : Dir n) (a : TangentDir u) :
    ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0,
      exposedBody K (angularDirection u a t) = exposedBody (exposedBody K u) (ambientTangent a) := by
  classical
  let P := verticesOfPoly (fun _ : Unit => K) (fun _ => poly)
  let F := exposedBody K u
  let H := exposedBody F (ambientTangent a)
  obtain ⟨p,hp,maximal,hval⟩ := face_slope_germ K poly u a.val.val
  have hp0 : inner ℝ p u.val = supportFn K u := hp.2
  have hp1 : inner ℝ p a.val.val = supportFn F (ambientTangent a) := by
    obtain ⟨q,hq,hqmax⟩ := exists_supportPoint F (ambientTangent a)
    exact le_antisymm (inner_le_supportFn F (ambientTangent a) hp) (hqmax ▸ maximal q hq)
  have scalar (x : Space n) (t : ℝ) : inner ℝ x (angularDirection u a t).val =
      Real.cos t*inner ℝ x u.val + Real.sin t*inner ℝ x a.val.val := by
    simp [angularDirection,circle,inner_add_right,real_inner_smul_right]
  have supc := hval.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have strict (x : ↥(P.nodes ())) : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0,
      inner ℝ x.val u.val ≠ supportFn K u →
      inner ℝ x.val (angularDirection u a t).val < inner ℝ p (angularDirection u a t).val := by
    by_cases active : inner ℝ x.val u.val = supportFn K u
    · exact Eventually.of_forall (fun _ h => False.elim (h active))
    have less := lt_of_le_of_ne (inner_le_supportFn K u (P.inside () _ x.property)) active
    have cont (z : Space n) : Continuous (fun t => inner ℝ z (circle u.val a.val.val t)) := by unfold circle; fun_prop
    have he := (cont x.val).continuousAt.tendsto.eventually_lt ((cont p).tendsto 0)
      (by simpa [circle,hp0] using less)
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ ht _ => ht
  filter_upwards [supc,Filter.eventually_all.mpr strict,self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < Real.pi from Real.pi_pos)).filter_mono nhdsWithin_le_nhds] with t val cmp tpos tpi
  have sint : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi tpos tpi
  let v := angularDirection u a t
  change exposedBody K v = H
  have suppv : supportFn K v = Real.cos t * supportFn K u + Real.sin t * inner ℝ p a.val.val := val
  have pv : inner ℝ p v.val = supportFn K v := by rw [scalar,suppv,hp0]
  have restricted (x : Space n) (hx : x ∈ F.carrier) :
      inner ℝ x v.val = supportFn K v ↔ inner ℝ x a.val.val = supportFn F (ambientTangent a) := by
    have active : inner ℝ x u.val = supportFn K u := hx.2
    rw [scalar,suppv,active,←hp1,add_right_inj,mul_right_inj' sint.ne']
  apply SetLike.ext'
  apply Subset.antisymm
  · change (exposedBody K v).carrier ⊆ H.carrier
    rw [show (exposedBody K v).carrier = convexHull ℝ (P.activeNodes () v : Set (Space n)) from P.exposed_hull_active () v]
    apply convexHull_min _ H.convex
    intro x h
    change x ∈ (P.nodes ()).filter (fun y => inner ℝ y v.val = supportFn K v) at h
    obtain ⟨hx,hv⟩ := Finset.mem_filter.mp h
    have hF : x ∈ F.carrier := ⟨P.inside () x hx,by
      by_contra fail
      exact (cmp ⟨x,hx⟩ fail).ne (hv.trans pv.symm)⟩
    exact ⟨hF,(restricted x hF).mp hv⟩
  · intro x hx
    exact ⟨hx.1.1,(restricted x hx.1).mpr hx.2⟩

end AFStability.Graph
