import CodexAIGCExteriorComplexificationBasis
import CodexAIGCFieldTensorPowerFiltration
import CodexAIGCFieldSymmetricExteriorPower

/-! Actual exterior quotient projections commute with the canonical complex
scalar extension. Prepared source awaiting compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {M I : Type*} [AddCommGroup M] [Module ℝ M] [LinearOrder I]

/-- Compatibility with the actual quotient projections, on the entire actual
complexified tensor power. -/
theorem exteriorComplexification_projection_square (b : Module.Basis I ℝ M) (k : ℕ) :
    (exteriorComplexificationBasisEquiv b k).toLinearMap.comp
      ((FieldExteriorPower.mk (K := ℝ) (V := M) k).baseChange ℂ) =
    (FieldExteriorPower.mk (K := ℂ) (V := Carrier M) k).comp
      (FieldTensorPowers.complexEquiv (K := ℝ) (V := M) k).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  let f : TensorPower ℝ k M →ₗ[ℝ] (⋀[ℂ]^k (Carrier M)) :=
    (((exteriorComplexificationBasisEquiv b k).toLinearMap.comp
      ((FieldExteriorPower.mk (K := ℝ) (V := M) k).baseChange ℂ)).restrictScalars ℝ).comp
        (TensorProduct.mk ℝ ℂ (TensorPower ℝ k M) z)
  let g : TensorPower ℝ k M →ₗ[ℝ] (⋀[ℂ]^k (Carrier M)) :=
    (((FieldExteriorPower.mk (K := ℂ) (V := Carrier M) k).comp
      (FieldTensorPowers.complexEquiv (K := ℝ) (V := M) k).toLinearMap).restrictScalars ℝ).comp
        (TensorProduct.mk ℝ ℂ (TensorPower ℝ k M) z)
  have h : f = g := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp [f,g, LinearMap.baseChange_tmul, FieldExteriorPower.mk_tprod,
      exteriorComplexificationBasisEquiv_ιMulti, FieldTensorPowers.complexEquiv_tprod]
  exact LinearMap.congr_fun h x

variable [FiniteDimensional ℝ M]

/-- An arbitrary tuple of actual Hodge vectors produces its genuine summed-type
wedge under the exterior scalar-extension comparison. -/
theorem exterior_wedge_mem_component_image (b : Module.Basis I ℝ M)
    {w : ℤ} (H : FieldPureHodgeStructure ℝ M w) (k : ℕ) (r : Fin k → ℤ)
    (x : Fin k → Carrier M) (hx : ∀ i, x i ∈ H.component (r i) (w-r i)) :
    exteriorPower.ιMulti ℂ k x ∈
      ((H.exteriorPower k).component (∑ i,r i) ((k:ℤ)*w-∑ i,r i)).map
        (exteriorComplexificationBasisEquiv b k).toLinearMap := by
  have ht := H.tensorPower_tprod_mem_component k r x hx
  have hw := (H.exteriorPowerProjection k).preserves_component
    (∑ i,r i) ((k:ℤ)*w-∑ i,r i) ht
  refine ⟨(FieldExteriorPower.mk (K := ℝ) (V := M) k).baseChange ℂ
    ((FieldTensorPowers.complexEquiv (K := ℝ) (V := M) k).symm
      (PiTensorProduct.tprod ℂ x)), hw, ?_⟩
  have h := LinearMap.congr_fun (exteriorComplexification_projection_square b k)
    ((FieldTensorPowers.complexEquiv (K := ℝ) (V := M) k).symm
      (PiTensorProduct.tprod ℂ x))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    FieldExteriorPower.mk_tprod] using h

end CodexAIGC.MixedHodge