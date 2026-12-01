import AFStability.GraphJacobian
import AFStability.IsometryVolume

/-! Euclidean volume and mixed volume under the transverse graph lift of a chart edge. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
open scoped Pointwise
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace U] [BorelSpace U]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

/-- Euclidean volume of a linear image in terms of an orthonormal frame in the source.
The two spaces can be distinct Euclidean subspaces of the same ambient space. -/
theorem volume_image_linearEquiv_gram (l : V ≃ₗ[ℝ] U)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) (S : Set V) :
    volume (l '' S) = ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ (fun i => l (b i))).det) * volume S := by
  classical
  let c := (stdOrthonormalBasis ℝ U).reindex (finCongr l.finrank_eq.symm)
  let e : V ≃ₗᵢ[ℝ] U := b.repr.trans c.repr.symm
  let T : V →ₗ[ℝ] V := e.symm.toLinearEquiv.toLinearMap.comp l.toLinearMap
  have gram : Matrix.gram ℝ (fun i => l (b i)) = Matrix.gram ℝ (fun i => T (b i)) := by
    ext i j
    exact (e.symm.inner_map_map _ _).symm
  have matrix : (Matrix.of fun i j => (b.repr (T (b j))).ofLp i) =
      LinearMap.toMatrix b.toBasis b.toBasis T := by
    ext i j
    simp [LinearMap.toMatrix_apply]
  have jac : Real.sqrt (Matrix.gram ℝ (fun i => l (b i))).det = |LinearMap.det T| := by
    rw [gram,Matrix.gram_eq_conjTranspose_mul b,matrix,Matrix.det_mul,Matrix.det_conjTranspose,
      LinearMap.det_toMatrix]
    simpa [←sq] using Real.sqrt_sq_eq_abs (LinearMap.det T)
  have images : l '' S = e '' (T '' S) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨T x,⟨x,hx,rfl⟩,e.apply_symm_apply _⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(e.apply_symm_apply _).symm⟩
  have he := e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (e '' (T '' S))
  rw [images,jac,← Measure.addHaar_image_linearMap volume T S]
  simpa [e.injective.preimage_image] using he.symm

/-- Finite-difference polarization inherits the Jacobian of the volume as a single factor. -/
theorem polarization_linearEquiv_gram (l : V ≃ₗ[ℝ] U)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) (L : List (Set V)) :
    polarization volume (L.map fun K => l '' K) =
      Real.sqrt (Matrix.gram ℝ (fun i => l (b i))).det * polarization volume L := by
  classical
  let h : Set V →+ Set U := { toFun := fun S => l '' S
                              map_zero' := by rw [Set.image_zero,map_zero]; rfl
                              map_add' := fun _ _ => Set.image_add l }
  have he : L.map (fun K => l '' K) = List.ofFn (fun i : Fin L.length => h (L.get i)) := by
    change List.map h L = List.ofFn (h ∘ L.get)
    rw [← List.map_ofFn,List.ofFn_get]
  rw [he,ofFn_indexPolar,show polarization volume L = indexPolar volume L.length L.get by
    rw [←ofFn_indexPolar,List.ofFn_get]]
  unfold indexPolar
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [← map_sum h]
  change _ * (volume (l '' _)).toReal = _
  rw [volume_image_linearEquiv_gram l b,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Lift from the transverse plane to the plane perpendicular to the normal of the chart. -/
def tiltLift (H : Submodule ℝ E) (x₀ : H) (v : E) : H →ₗ[ℝ] E :=
  H.subtype - ((innerₛₗ ℝ x₀).smulRight v)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tiltLift_apply (H : Submodule ℝ E) (x₀ y : H) (v : E) :
    tiltLift H x₀ v y = (y : E) - (inner ℝ y x₀) • v := by
  change _ - (inner ℝ x₀ y) • v = _
  rw [real_inner_comm x₀ y]
  rfl

theorem tiltLift_leftInverse (H : Submodule ℝ E) (x₀ : H) (v : E) (hv : v ∈ Hᗮ) :
    Function.LeftInverse H.orthogonalProjection (tiltLift H x₀ v) := by
  intro y
  rw [tiltLift_apply,map_sub,map_smul,Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero hv]
  simp

/-- Actual mixed volumes of the lifted face sets in their Euclidean graph plane. -/
theorem polarization_tilted_faces (H : Submodule ℝ E) (x₀ : H) (v : E) (hv : v ∈ Hᗮ)
    (unit : ‖v‖ = 1) (L : List (Set H)) :
    polarization volume (L.map fun F => (tiltLift H x₀ v).rangeRestrict '' F) =
      Real.sqrt (1 + ‖x₀‖ ^ 2) * polarization volume L := by
  classical
  let b := stdOrthonormalBasis ℝ H
  let l := LinearEquiv.ofInjective (tiltLift H x₀ v) (tiltLift_leftInverse H x₀ v hv).injective
  change polarization volume (L.map fun F => l '' F) = _
  rw [polarization_linearEquiv_gram l b]
  congr 1
  rw [←projected_face_jacobian H b x₀ v unit hv]
  congr 2
  ext i j
  change inner ℝ (tiltLift H x₀ v (b i)) (tiltLift H x₀ v (b j)) = _
  rw [tiltLift_apply,tiltLift_apply]
  rfl

end AFStability.Graph
