import AFStability.OneBlockAtlas

/-! Selection of the fixed polytopal reference after the tests determining
all equatorial coefficients have been specified. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Quadrature Set MeasureTheory
variable {k d : ℕ}

/-- The reference matches the intrinsic mass, normal moment, second moment
and all supplied continuous tests. Its body is explicitly centered by
translation to contain zero. -/
theorem polytopal_reference_for_tests {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ)
    (m : ℕ) (g : Fin m → C(Dir d,ℝ)) :
    ∃ (A : Body d) (ν : Area d), direction A = ⊤ ∧ IsSurfaceArea A ν ∧ isPoly A ∧
      (0 : Space d) ∈ A.carrier ∧ SampleData ξ ν ∧ (∀ j, moment ν (g j) = moment ξ (g j)) := by
  have hd : 2 ≤ d := by
    have he : d = blockDim C a := by simpa [Space,blockDim] using e.toLinearEquiv.finrank_eq
    rw [he]; exact PartI.blockDim_ge_two a
  letI : Nonempty (Dir d) := by
    obtain ⟨l,rfl⟩ : ∃ l, d=l+2 := ⟨d-2,by omega⟩
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0 : Space (l+2))) (r:=1)).mpr zero_le_one
    exact ⟨⟨x,hx⟩⟩
  let tr := fun _ : Unit => (0:ℝ)
  let D := fun _ : Unit => (0 : C(Dir d,ℝ))
  obtain ⟨_,_,select⟩ := finiteCriticalTraces ξ (sphereMoments d) tr D
    (fun _ => le_rfl) (fun _ _ => by simp [D]) (fun _ => ⟨0,fun _ => by simp [tr]⟩)
  obtain ⟨ν,hf,hm,hM,hg,_⟩ := select m g
  obtain ⟨_,_,realize⟩ := bounded_minkowski_realization hd ξ (PartI.intrinsic_area_spanning hc a e source)
    (PartI.intrinsic_area_centered hc a e source)
  obtain ⟨A,hA,hξ,hp,h0,_⟩ := realize ν hm hM hf
  exact ⟨A,ν,hA,hξ,hp,h0,⟨hf,hm,hM⟩,hg⟩

end AFStability.OneBlock
