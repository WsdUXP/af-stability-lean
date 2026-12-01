import AFStability.GraphFanRealization
import AFStability.GraphArcFaces

/-! Ordered half-edges index the genuine neighbors of a facet exactly
once, independently of the orientation chosen for each unoriented edge. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n m l : ℕ}

def MinorArc.reversed {u v : Dir n} (q : MinorArc u v) : MinorArc v u where
  length := q.length
  positive := q.positive
  short := q.short
  tangent := q.incoming
  incoming := q.tangent
  endpoint := q.reverse_expr
  backward := by
    calc
      q.tangent.val.val = (Real.cos q.length ^ 2 + Real.sin q.length ^ 2) • q.tangent.val.val := by
        rw [add_comm,Real.sin_sq_add_cos_sq,one_smul]
      _ = _ := by
        rw [q.backward,q.endpoint]
        simp only [circle,smul_add,smul_sub,smul_smul]
        module

namespace HalfIndex
variable {R : Body n} (N : Fin m → Dir n) (s d : Fin l → Fin m)
abbrev origin (s d : Fin l → Fin m) : Fin l ⊕ Fin l → Fin m := Sum.elim s d
abbrev target (s d : Fin l → Fin m) : Fin l ⊕ Fin l → Fin m := Sum.elim d s
abbrev underlying : Fin l ⊕ Fin l → Fin l := Sum.elim id id

def arc (A : ∀ j, MinorArc (N (s j)) (N (d j))) : (h : Fin l ⊕ Fin l) → MinorArc (N (origin s d h)) (N (target s d h))
  | .inl j => A j
  | .inr j => (A j).reversed

theorem incident (ne : ∀ j, IncidentPair R (N (s j)) (N (d j))) (h : Fin l ⊕ Fin l) :
    IncidentPair R (N (origin s d h)) (N (target s d h)) := by
  cases h with
  | inl j => exact ne j
  | inr j => exact incidentPair_symm (ne j)

private theorem pair_cases {α : Type*} [DecidableEq α] {u v p q : α} (ne : u ≠ v)
    (eq : ({u,v} : Finset α) = {p,q}) : (u=p ∧ v=q) ∨ (u=q ∧ v=p) := by
  have hu : u ∈ ({p,q} : Finset _) := by rw [←eq]; simp
  have hv : v ∈ ({p,q} : Finset _) := by rw [←eq]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with x|x <;> rcases hv with y|y
  · exact (ne (x.trans y.symm)).elim
  · exact Or.inl ⟨x,y⟩
  · exact Or.inr ⟨x,y⟩
  · exact (ne (x.trans y.symm)).elim

theorem index_unique (E : Fin l ≃ FanEdge R) (inc : ∀ j, IncidentPair R (N (s j)) (N (d j)))
    (en : ∀ j, (E j).val = {N (s j),N (d j)}) (u v : Dir n) (pair : IncidentPair R u v) :
    ∃! h : Fin l ⊕ Fin l, N (origin s d h)=u ∧ N (target s d h)=v := by
  classical
  let e : FanEdge R := ⟨{u,v},u,v,pair,rfl⟩
  let j := E.symm e
  have ej : E j=e := E.apply_symm_apply _
  have endpoints : ({N (s j),N (d j)} : Finset _) = {u,v} := (en j).symm.trans (congrArg Subtype.val ej)
  have ex : ∃ h : Fin l ⊕ Fin l, N (origin s d h)=u ∧ N (target s d h)=v := by
    obtain (⟨hs,hd⟩|⟨hs,hd⟩) := pair_cases (inc j).1 endpoints
    · exact ⟨.inl j,hs,hd⟩
    · exact ⟨.inr j,hd,hs⟩
  obtain ⟨a,ha⟩ := ex
  have index (h : Fin l ⊕ Fin l) (hu : N (origin s d h)=u) (hv : N (target s d h)=v) : underlying h=j := by
    apply E.injective
    rw [ej]
    apply Subtype.ext
    cases h with
    | inl x => change N (s x)=u at hu; change N (d x)=v at hv; exact (en x).trans (by change ({N (s x),N (d x)} : Finset _)={u,v}; rw [hu,hv])
    | inr x => change N (d x)=u at hu; change N (s x)=v at hv; exact (en x).trans (by change ({N (s x),N (d x)} : Finset _)={u,v}; rw [←hu,←hv]; exact Finset.pair_comm _ _)
  refine ⟨a,ha,fun h ⟨hu,hv⟩ => ?_⟩
  have e : underlying h=underlying a := (index _ hu hv).trans (index _ ha.1 ha.2).symm
  cases h with
  | inl x =>
    cases a with
    | inl y => exact congrArg Sum.inl e
    | inr y => change x=y at e; subst y; exact (pair.1 (hu.symm.trans ha.2)).elim
  | inr x =>
    cases a with
    | inl y => change x=y at e; subst y; exact (pair.1 (hu.symm.trans ha.2)).elim
    | inr y => exact congrArg Sum.inr e

end HalfIndex
end AFStability.Graph
