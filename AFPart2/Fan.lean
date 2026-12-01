import AFPart2.SupportOperations
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.Linarith

/-! Normal directions and piecewise linear functions used in Sections 4–5.
Cones are intersected with the unit sphere because all functions are
positively homogeneous. A normal cone at a nonvertex is also allowed. -/
noncomputable section
open Set
open scoped Pointwise
namespace AFPart2.Geometry
variable {n : ℕ}

def normalsAt (K : Body n) (x : Space n) : Set (Dir n) :=
  {u | linearFn x u = supportFn K u}

def faceAt (K : Body n) (u : Dir n) : Set (Space n) :=
  {x | x ∈ K.carrier ∧ u ∈ normalsAt K x}

def facetNormals (K : Body n) : Set (Dir n) :=
  {u | Module.finrank ℝ (Submodule.span ℝ (faceAt K u - faceAt K u)) + 1 = n}

def simple (K : Body n) : Prop := isPoly K ∧ direction K = ⊤ ∧
  ∀ x ∈ K.carrier.extremePoints ℝ, (normalsAt K x ∩ facetNormals K).ncard = n

def refines (K L : Body n) : Prop :=
  ∀ x ∈ K.carrier, ∃ y ∈ L.carrier, normalsAt K x ⊆ normalsAt L y

def PL (K : Body n) (f : Dir n → ℝ) : Prop :=
  ∀ x ∈ K.carrier, ∃ v : Space n, EqOn f (linearFn v) (normalsAt K x)

theorem refines_refl (K : Body n) : refines K K := fun x hx => ⟨x,hx,Subset.rfl⟩

theorem refines_trans {K L M : Body n} (h : refines K L) (h' : refines L M) : refines K M := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x hx
  obtain ⟨z,hz,hyz⟩ := h' y hy
  exact ⟨z,hz,hxy.trans hyz⟩

theorem supportFn_PL_of_refines {K L : Body n} (h : refines K L) : PL K (supportFn L) := by
  intro x hx
  obtain ⟨y,_,hy⟩ := h x hx
  exact ⟨y,fun _ hu => (hy hu).symm⟩

theorem normalsAt_add {K L : Body n} {x y : Space n} (hx : x ∈ K.carrier) (hy : y ∈ L.carrier) :
    normalsAt (K+L) (x+y) = normalsAt K x ∩ normalsAt L y := by
  ext u
  change linearFn (x+y) u = supportFn (K+L) u ↔
    linearFn x u = supportFn K u ∧ linearFn y u = supportFn L u
  rw [supportFn_add]
  simp only [linearFn,inner_add_left,Pi.add_apply]
  constructor
  · intro h
    have hx' := inner_le_supportFn K u hx
    have hy' := inner_le_supportFn L u hy
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    rw [h,h']

theorem sum_refines_left (K L : Body n) : refines (K+L) K := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hz
  exact ⟨x,hx,(normalsAt_add hx hy).le.trans inter_subset_left⟩

theorem sum_refines_right (K L : Body n) : refines (K+L) L := by
  simpa [add_comm] using sum_refines_left L K

theorem normalsAt_pos_smul (K : Body n) (x : Space n) {c : ℝ} (hc : 0 < c) :
    normalsAt (c • K) (c • x) = normalsAt K x := by
  ext u
  change linearFn (c • x) u = supportFn (c • K) u ↔ _
  simp [normalsAt,linearFn,supportFn_pos_smul hc.le, real_inner_smul_left, hc.ne']

theorem pl_add {K : Body n} {f g : Dir n → ℝ} (hf : PL K f) (hg : PL K g) : PL K (f+g) := by
  intro x hx
  obtain ⟨v,hv⟩ := hf x hx
  obtain ⟨w,hw⟩ := hg x hx
  exact ⟨v+w,fun u hu => by simp [linearFn, inner_add_left, hv hu, hw hu]⟩

theorem pl_smul {K : Body n} {f : Dir n → ℝ} (c : ℝ) (hf : PL K f) : PL K (c • f) := by
  intro x hx
  obtain ⟨v,hv⟩ := hf x hx
  exact ⟨c • v,fun u hu => by simp [linearFn,real_inner_smul_left,hv hu]⟩

theorem pl_of_refines {K L : Body n} {f : Dir n → ℝ} (h : refines K L) (hf : PL L f) : PL K f := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x hx
  obtain ⟨v,hv⟩ := hf y hy
  exact ⟨v,hv.mono hxy⟩

end AFPart2.Geometry
