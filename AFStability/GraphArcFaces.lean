import AFStability.GraphArcSubcone
import AFStability.GraphEdgeAtoms

/-! The exposed face inside an open edge is exactly the intersection of
its two endpoint faces. Iterated exposure along its genuine outgoing tangent
gives that same intersection. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

theorem face_open_twoCone {K : Body n} {u v w : Dir n} {y : Space n} (hy : y ∈ K.carrier)
    (hu : u ∈ normalsAt K y) (hv : v ∈ normalsAt K y) (hw : w ∈ openTwoCone u v) :
    (exposedBody K w).carrier = (exposedBody K u).carrier ∩ (exposedBody K v).carrier := by
  obtain ⟨a,ha,b,hb,e⟩ := hw
  have yw := twoCone_normal hy hu hv (show w ∈ twoCone u v from ⟨a,ha.le,b,hb.le,e⟩)
  have formula (z : Space n) : linearFn z w = a*linearFn z u + b*linearFn z v := by
    simp [linearFn,e,inner_add_right,real_inner_smul_right]
  ext x
  constructor
  · intro hx
    have hu' := inner_le_supportFn K u hx.1
    have hv' := inner_le_supportFn K v hx.1
    change linearFn x u ≤ supportFn K u at hu'
    change linearFn x v ≤ supportFn K v at hv'
    have h := (show linearFn x w = supportFn K w from hx.2).trans (Eq.symm yw)
    rw [formula,formula,show linearFn y u = supportFn K u from hu,show linearFn y v = supportFn K v from hv] at h
    have xu : linearFn x u = supportFn K u := by
      by_contra hn
      nlinarith [mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hu' hn)),mul_nonneg hb.le (sub_nonneg.mpr hv')]
    have xv : linearFn x v = supportFn K v := by nlinarith
    exact ⟨⟨hx.1,xu⟩,hx.1,xv⟩
  · rintro ⟨xu,xv⟩
    exact ⟨xu.1,twoCone_normal xu.1 xu.2 xv.2 ⟨a,ha.le,b,hb.le,e⟩⟩

private theorem nested_of_resolved {K : Body n} {u v a : Dir n} {y : Space n} (hy : y ∈ K.carrier)
    (hu : u ∈ normalsAt K y) (hv : v ∈ normalsAt K y) (c d : ℝ) (hd : 0 < d) (eq : v.val = c • u.val + d • a.val) :
    (exposedBody (exposedBody K u) a).carrier = (exposedBody K u).carrier ∩ (exposedBody K v).carrier := by
  have expr (p : Space n) : linearFn p v = c*linearFn p u+d*linearFn p a := by
    simp [linearFn,eq,inner_add_right,real_inner_smul_right]
  have vy := expr y
  rw [show linearFn y u = supportFn K u from hu,show linearFn y v = supportFn K v from hv] at vy
  have on (p : Space n) (hp : p ∈ (exposedBody K u).carrier) : linearFn p v = c*supportFn K u + d*linearFn p a := by
    rw [expr,show linearFn p u = supportFn K u from hp.2]
  obtain ⟨z,hz,hza⟩ := exists_supportPoint (exposedBody K u) a
  change linearFn z a = supportFn (exposedBody K u) a at hza
  have bound : linearFn z v ≤ supportFn K v := inner_le_supportFn K v hz.1
  have ya : linearFn y a = supportFn (exposedBody K u) a := by
    apply le_antisymm (inner_le_supportFn (exposedBody K u) a (show y∈(exposedBody K u).carrier from ⟨hy,hu⟩))
    change supportFn (exposedBody K u) a ≤ linearFn y a
    rw [←hza]
    rw [on z hz,vy] at bound
    exact le_of_mul_le_mul_left (le_of_add_le_add_left bound) hd
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,hx.1.1,?_⟩
    change linearFn x v = supportFn K v
    rw [on _ hx.1,show linearFn x a = supportFn (exposedBody K u) a from hx.2,←ya,←vy]
  · rintro ⟨xu,xv⟩
    refine ⟨xu,?_⟩
    have h := on x xu
    rw [show linearFn x v = supportFn K v from xv.2] at h
    change linearFn x a = supportFn (exposedBody K u) a
    rw [←ya]
    nlinarith

namespace MinorArc
variable {u v : Dir n} (q : MinorArc u v)

theorem reverse_expr : u.val = Real.cos q.length • v.val + Real.sin q.length • q.incoming.val.val := by
  calc
    u.val = (Real.cos q.length ^ 2 + Real.sin q.length ^ 2) • u.val := by
      rw [add_comm,Real.sin_sq_add_cos_sq,one_smul]
    _ = _ := by
      rw [q.backward,q.endpoint]
      simp only [circle,smul_add,smul_sub,smul_smul]
      module

theorem nested_src {K : Body n} {y : Space n} (hy : y ∈ K.carrier) (hu : u ∈ normalsAt K y) (hv : v ∈ normalsAt K y) :
    (exposedBody (exposedBody K u) (ambientTangent q.tangent)).carrier = (exposedBody K u).carrier ∩ (exposedBody K v).carrier :=
  nested_of_resolved hy hu hv _ _ (Real.sin_pos_of_pos_of_lt_pi q.positive q.short) q.endpoint

theorem nested_dst {K : Body n} {y : Space n} (hy : y ∈ K.carrier) (hu : u ∈ normalsAt K y) (hv : v ∈ normalsAt K y) :
    (exposedBody (exposedBody K v) (ambientTangent q.incoming)).carrier = (exposedBody K u).carrier ∩ (exposedBody K v).carrier :=
  (nested_of_resolved hy hv hu _ _ (Real.sin_pos_of_pos_of_lt_pi q.positive q.short) q.reverse_expr).trans (inter_comm _ _)

end MinorArc
end AFStability.Graph
