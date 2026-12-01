import AFPart2.HausdorffError
import AFPart2.Stages
import AFPart2.Blocks
import AFPart2.VirtualLattice
import AFPart2.Endgame
import AFPart2.Transfer

/-! The fixed original virtual body in Section 5. The final change from the
auxiliary reference polytopes to the ball is carried out with genuine mixed
volumes and the measure identity. -/
open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace AFPart2.Geometry
variable {k : ℕ}

/-- A uniform change of reference, with the explicit AF coefficient bounded
by uniform two-sided geometric data. -/
theorem changeReference_limit
    (D : ℕ → Refs k) (R : ℕ → Body (k+2)) (g : ℕ → Virtual (k+2))
    (hprim : ∀ j, Stability.PrimitiveAF (form (D j)) (atom (R j)))
    (hBB : ∀ j, 0 ≤ mv (D j) (ball _) (ball _))
    (hBR : ∀ j, 0 ≤ mv (D j) (ball _) (R j))
    {d M : ℝ} (hd : 0 < d) (hlow : ∀ j, d ≤ mv (D j) (R j) (R j))
    (hupp : ∀ j, mv (D j) (ball _) (R j) ≤ M)
    (hR : Tendsto (fun j ↦ form (D j) (g j) (atom (R j))) atTop (𝓝 0))
    (hE : Tendsto (fun j ↦ form (D j) (g j) (g j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ form (D j) (g j) (atom (ball _))) atTop (𝓝 0) := by
  let C := 2*M / min 1 d
  have hC j : 2 * mv (D j) (ball _) (R j) / min 1 (mv (D j) (R j) (R j)) ≤ C := by
    dsimp [C]
    exact div_le_div₀ (mul_nonneg (by norm_num) ((hBR j).trans (hupp j)))
      (mul_le_mul_of_nonneg_left (hupp j) (by norm_num)) (lt_min one_pos hd)
      (min_le_min_left _ (hlow j))
  have hz := (hR.abs.add hE.abs.sqrt).const_mul C
  have hlim : Tendsto (fun j ↦ |form (D j) (g j) (atom (ball _))|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ abs_nonneg _) _ (by simpa using hz)
    intro j
    exact (af_estimate_mixedVolume (D j) (R j) (ball _) (g j) (form_symm _)
      (hd.trans_le (hlow j)) (hprim j) (hBR j) (hBB j)).trans
        (mul_le_mul_of_nonneg_right (hC j) (by positivity))
  exact squeeze_zero_norm (fun j ↦ by simp [Real.norm_eq_abs]) hlim

/-- Extending the area identity from bodies to virtual bodies also proves
that a vanishing evaluated support function is radical for every test. -/
theorem zeroEval_radical_of_areas (D : Refs k)
    (areas : ∀ X : Body (k+2), ∃ μ : Area (k+2), IsArea D X μ)
    (x : Virtual (k+2)) (hx : eval x = 0) : AFPart2.inRadical (form D) x := by
  apply radical_of_tests
  intro X
  obtain ⟨μ,hμ⟩ := areas X
  have h := virtual_area_representation D X μ hμ x
  rw [hx] at h
  have hd : 0 < ((k+2 : ℕ) : ℝ) := by positivity
  exact (mul_eq_zero.mp (by simpa using h.symm)).resolve_left hd.ne'

/-- The last paragraph of `lem:approximate-original`. The input is the
approximation at R and the small self-energy at the original function.
The mixed measures of B are actual finite Borel measures. -/
theorem original_ball_error
    (D : ℕ → Refs k) (R : ℕ → Body (k+2)) (μB : ℕ → Area (k+2))
    (hμB : ∀ j, IsArea (D j) (ball _) (μB j))
    (N : ℕ → ℕ) (u : (j : ℕ) → Fin (N j) → Dir (k+2))
    (w : (j : ℕ) → Fin (N j) → ℝ)
    (hatom : ∀ j x, ((k+2 : ℕ) : ℝ) * form (D j) x (atom (R j)) = ∑ i, w j i * eval x (u j i))
    (desc : ∀ j x, eval x = 0 → AFPart2.inRadical (form (D j)) x)
    (locality : ∀ j, DisjointLocality (D j))
    (hprim : ∀ j, Stability.PrimitiveAF (form (D j)) (atom (R j)))
    (hBB : ∀ j, 0 ≤ mv (D j) (ball _) (ball _))
    (hBR : ∀ j, 0 ≤ mv (D j) (ball _) (R j))
    {d M : ℝ} (hd : 0 < d) (hlow : ∀ j, d ≤ mv (D j) (R j) (R j))
    (hupp : ∀ j, mv (D j) (ball _) (R j) ≤ M)
    (f : Virtual (k+2)) (r : ℕ → Virtual (k+2))
    (hker : ∀ j, AFPart2.inRadical (form (D j)) (r j))
    (hen : Tendsto (fun j ↦ form (D j) f f) atTop (𝓝 0))
    (herr : Tendsto (fun j ↦ ∑ i, w j i * |eval f (u j i) - eval (r j) (u j i)|) atTop (𝓝 0)) :
    Tendsto (fun j ↦ l1 (μB j) (eval f - eval (r j))) atTop (𝓝 0) := by
  choose b hb hE using fun j ↦ virtual_abs_self (D j) (locality j)
    (desc j) (f-r j)
  have hdeg : (0 : ℝ) < (k+2 : ℕ) := by positivity
  have hR : Tendsto (fun j ↦ form (D j) (b j) (atom (R j))) atTop (𝓝 0) := by
    have hz := herr.const_mul (((k+2 : ℕ) : ℝ)⁻¹)
    simp only [mul_zero] at hz
    apply hz.congr
    intro j
    rw [← inv_mul_cancel_left₀ hdeg.ne' (form (D j) (b j) (atom (R j))), hatom j (b j)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [hb]
  have hq : Tendsto (fun j ↦ form (D j) (b j) (b j)) atTop (𝓝 0) := by
    apply hen.congr
    intro j
    rw [hE]
    simp [form_symm (D j) f (r j), hker j f, hker j (r j)]
  have hfin := (changeReference_limit D R b hprim hBB hBR hd hlow hupp hR hq).const_mul
    ((k+2 : ℕ) : ℝ)
  simp only [mul_zero] at hfin
  apply hfin.congr
  intro j
  rw [← virtual_area_representation _ _ _ (hμB j) _]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (by intro x; simpa using hb j x)

/-- Replacing bodies outside the maximal blocks keeps the same degenerate
functions, with the index changed to the matching block. -/
theorem transportDegenerate {C D : Refs k} (same : sameBlocks C D)
    (a : MaxBlock C) {χ : Sph k} (hχ : Degenerate C a χ) :
    ∃ b : MaxBlock D, Degenerate D b χ := by
  obtain ⟨b, hb⟩ := same.1 a
  have hspace : blockSpace D b.val = blockSpace C a.val := by
    rw [hb]
    apply iSup_congr
    intro i
    apply iSup_congr
    intro hi
    rw [same.2.2 a i hi]
  have hI (K : Body (k+2)) : intrinsic D b K = intrinsic C a K := by
    unfold intrinsic
    rw [hspace,hb]
    exact (intrinsicFor_congr (same.2.2 a) _ K).symm
  obtain ⟨M,N,hM,hN,hMN,hf⟩ := hχ
  exact ⟨b,M,N,hspace ▸ hM, hspace ▸ hN,(hI M).trans (hMN.trans (hI N).symm),hf⟩

/-- All the representatives produced at stage zero remain radical under each
subsequent collection with identical blocks. -/
theorem sameBlocks_kernel {C D : Refs k} {μ : Area (k+2)} (same : sameBlocks C D)
    (bg : Background D μ) (r : Virtual (k+2)) (hr : exactExpression C (eval r)) :
    AFPart2.inRadical (form D) r := by
  classical
  obtain ⟨s,χ,hχ,hrep⟩ := hr
  choose b hb using fun a ↦ transportDegenerate same a (hχ a)
  choose v hval hker using fun a ↦ bg.block (b a) (χ a) (hb a)
  obtain ⟨t,ht,htker⟩ := bg.translation s
  have hzero : AFPart2.inRadical (form D) (r - (t + ∑ a, v a)) := by
    apply bg.support
    intro u _
    simp [ht,hval,Finset.sum_apply,hrep u]
  intro x
  simpa [LinearMap.sum_apply,htker x,show ∀ a, form D (v a) x = 0 from fun a ↦ hker a x]
    using hzero x

/-- Finite approximating fan/stage data of Section 5. All slots outside the
fixed blocks may enlarge their direction spaces. The single body H dominates
every reference, ball and auxiliary polytope in the construction. -/
structure OriginalStages (C : Refs k) where
  F : Stages.Fan k
  S : ℕ → Stages.Stage F
  depth : ℕ
  ε : ℕ → ℝ
  pos : ∀ j, 0 < ε j
  unit : ∀ j, ε j ≤ 1
  tends : Tendsto ε atTop (𝓝 0)
  terminal : Stages.Terminal C (S 0)
  step : ∀ m, m < depth → Stages.Step (S m) (S (m+1)) ε
  poly : ∀ j i, isPoly ((S depth).refs j i)
  directions : ∀ m, m ≤ depth → ∀ j i, direction (C i) ≤ direction ((S m).refs j i)
  fixed : ∀ m, m ≤ depth → ∀ j (a : MaxBlock C) i, i ∈ a.val → C i = (S m).refs j i
  box : Body (k+2)
  enclosesC : ∀ i, C i ≤ box
  enclosesD : ∀ j i, (S depth).refs j i ≤ box
  enclosesR : ∀ j, F.R j ≤ box
  enclosesB : ball _ ≤ box
  distanceFactor : ℝ
  nonnegFactor : 0 ≤ distanceFactor
  close : ∀ j i, dist ((S depth).refs j i) (C i) ≤ distanceFactor * ε j

theorem OriginalStages.blocks {C : Refs k} (A : OriginalStages C) (hc : Critical C)
    {m : ℕ} (hm : m ≤ A.depth) (j : ℕ) : sameBlocks C ((A.S m).refs j) := by
  have h := maximalBlocks_preserved hc (A.directions m hm j)
    (fun a i hi ↦ congrArg direction (A.fixed m hm j a i hi).symm)
  exact ⟨fun a ↦ (h.2 a.val).mp ⟨a,rfl⟩, fun b ↦ (h.2 b.val).mpr ⟨b,rfl⟩, A.fixed m hm j⟩

/-- The genuine first-order mixed-volume estimate implies the stage energy
hypothesis at the terminal depth, with its stated exponent. -/
theorem OriginalStages.initial {C : Refs k} (A : OriginalStages C)
    (laws : ReferenceSlotLaws k) (f : Virtual (k+2)) (hf : AFPart2.inRadical (form C) f) :
    Stages.Energy (A.S A.depth) (fun j ↦ A.ε j ^ AFPart2.Transfer.exponent A.depth) (fun _ ↦ f) ∧
      Tendsto (fun j ↦ form ((A.S A.depth).refs j) f f) atTop (𝓝 0) := by
  let D := (A.S A.depth).refs
  let n : ℝ := (k+2 : ℕ)
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ k+2 by omega)
  have hn₀ : 0 < n := lt_of_lt_of_le zero_lt_one hn
  obtain ⟨c,hc,h⟩ := initial_energy_bound_const laws C D A.F.R A.box A.ε A.distanceFactor
    A.nonnegFactor A.pos A.unit A.enclosesC A.enclosesD A.enclosesB A.enclosesR A.close f hf
  have he : ∀ j, |form (D j) f f| ≤ c * A.ε j :=
    fun j ↦ (le_add_of_nonneg_left (sq_nonneg _)).trans (h j)
  constructor
  · unfold Stages.Energy
    let scale (j : ℕ) := A.ε j ^ AFPart2.Transfer.exponent A.depth
    have hs j : 0 < scale j := Real.rpow_pos_of_pos (A.pos j) _
    apply (Asymptotics.isLittleO_iff_tendsto (fun j hz ↦ ((hs j).ne' hz).elim)).mpr
    have hlim := (AFPart2.Transfer.firstOrderSmall A.depth A.pos A.tends).const_mul (n^2*c)
    apply squeeze_zero (fun j ↦ div_nonneg (by positivity) (hs j).le) _ (by simpa using hlim)
    intro j
    change (|n * form (D j) f (atom (A.F.R j))|^2 + |n * form (D j) f f|) / scale j ≤ _
    rw [abs_mul,abs_mul,abs_of_pos hn₀]
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hs j).le
    have h' := mul_le_mul_of_nonneg_left (h j) (sq_nonneg n)
    have hnn : n ≤ n^2 := by nlinarith [mul_nonneg hn₀.le (sub_nonneg.mpr hn)]
    nlinarith [mul_le_mul_of_nonneg_right hnn (abs_nonneg (form (D j) f f))]
  · exact squeeze_zero_norm (fun j ↦ by simpa [Real.norm_eq_abs] using he j)
      (by simpa using A.tends.const_mul c)

/-- Proposition `lem:approximate-original` from the one-at-a-time construction,
the classical mixed-volume laws, and the polytopal model at stage zero.
In particular, no asymptotic energy or representation estimate is an input. -/
theorem approximateOriginal_of_stages {C : Refs k} (hc : Critical C)
    (build : allBlocksPoly C → OriginalStages C) (laws : ReferenceSlotLaws k)
    (area : ∀ D : Refs k, Critical D → ∃ μ : Area (k+2), IsArea D (ball _) μ ∧ Background D μ)
    (locality : ∀ D : Refs k, Critical D → DisjointLocality D) : ApproximateOriginal C := by
  intro hp f hf
  let A := build hp
  let T := A.S A.depth
  let D := T.refs
  have hcrit (m : ℕ) (hm : m ≤ A.depth) (j : ℕ) : Critical ((A.S m).refs j) :=
    critical_of_blockDimensions_le hc (fun J ↦ Submodule.finrank_mono
      (iSup₂_mono (fun i _ ↦ A.directions m hm j i)))
  choose μ hμ hbg using fun m (hm : m ≤ A.depth) j ↦ area _ (hcrit m hm j)
  have desc (m : ℕ) (hm : m ≤ A.depth) (j : ℕ) (z : Virtual (k+2)) (hz : eval z = 0) :
      AFPart2.inRadical (form ((A.S m).refs j)) z :=
    (hbg m hm j).support z (fun _ _ ↦ by simp [hz])
  have ker (m : ℕ) (hm : m ≤ A.depth) (j : ℕ) (r : Virtual (k+2)) (hr : exactExpression C (eval r)) :
      AFPart2.inRadical (form ((A.S m).refs j)) r :=
    sameBlocks_kernel (A.blocks hc hm j) (hbg m hm j) r hr
  obtain ⟨he,hq⟩ := A.initial laws f hf
  obtain ⟨r,hr,hR⟩ := Stages.inductive_approximation C A.S A.ε A.depth A.pos A.unit A.terminal A.step
    (fun m hm j ↦ locality _ (hcrit (m+1) hm j)) (fun m hm ↦ desc (m+1) hm)
    (fun m hm ↦ ker (m+1) hm) (fun _ ↦ f) he
  let ν := μ A.depth le_rfl
  have hμB j : IsArea (D j) (ball _) (ν j) := hμ _ le_rfl j
  have hn : (0 : ℝ) < (k+2 : ℕ) := by positivity
  obtain ⟨d,hd,hdR⟩ := T.volumeLower
  have hlow j : d / (k+2 : ℕ) ≤ mv (D j) (A.F.R j) (A.F.R j) := by
    apply (div_le_iff₀ hn).mpr
    simpa [T,D,Stages.Q,mul_comm] using hdR j
  have hBR j : 0 ≤ mv (D j) (ball _) (A.F.R j) := by
    have h := T.area j (atom (ball _))
    have hpos : 0 ≤ ∑ i, T.weight j i * A.F.ev j (atom (ball _)) i := by
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (T.positive j i)
      change 0 ≤ eval (atom (ball _)) _
      simp [supportFn_ball]
    rw [← h] at hpos
    simpa [T,D,Stages.Q, hn] using (nonneg_of_mul_nonneg_right
      (show 0 ≤ ((k+2 : ℕ) : ℝ) * mv (D j) (ball _) (A.F.R j) by
        simpa [T,D,Stages.Q] using hpos) hn)
  have hupper j : mv (D j) (ball _) (A.F.R j) ≤ mv (fun _ ↦ A.box) A.box A.box :=
    laws.mono (A.enclosesD j) A.enclosesB (A.enclosesR j)
  have hBall := original_ball_error D A.F.R ν hμB A.F.N A.F.u T.weight
    (fun j x ↦ T.area j x) (desc A.depth le_rfl) (fun j ↦ locality _ (hcrit _ le_rfl j))
    (fun j ↦ (hbg _ le_rfl j).primitive _ ((div_pos hd hn).trans_le (hlow j)))
    (fun j ↦ (hbg _ le_rfl j).nonneg _) hBR (div_pos hd hn) hlow hupper f r
    (fun j ↦ ker _ le_rfl j _ (hr j)) hq hR
  refine ⟨⟨D,ν,(fun j ↦ eval (r j)),A.poly,A.blocks hc le_rfl,?_,hμB,hr,hBall⟩⟩
  intro i
  change Tendsto (fun j ↦ Metric.hausdorffDist (↑(D j i) : Set (Space (k+2)))
    (↑(C i) : Set (Space (k+2)))) atTop (𝓝 0)
  simp only [ConvexBody.hausdorffDist_coe]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ A.close j i) (by simpa using A.tends.const_mul _)

end AFPart2.Geometry
