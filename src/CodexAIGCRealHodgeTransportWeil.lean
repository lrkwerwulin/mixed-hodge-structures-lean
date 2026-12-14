import CodexAIGCRealHodgeHom
import CodexAIGCRealMultiweightTorusNaturality
noncomputable section
namespace CodexAIGC.MixedHodge.RealHodgeStructure
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

/-- The actual carrier equivalence is a Hodge morphism into the transported
structure because its components are genuine images. -/
def transportMorphism (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) :
    RealHodgeMorphism H (H.transport e) where
  linear := e.toLinearMap
  preserves := by
    intro i
    exact le_rfl

theorem transport_weil (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) :
    e.toLinearMap.comp H.realWeilEquiv.toLinearMap =
      (H.transport e).realWeilEquiv.toLinearMap.comp e.toLinearMap :=
  (H.transportMorphism e).realWeil_naturality
theorem transport_weil_inverse (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) :
    e.symm.toLinearMap.comp (H.transport e).realWeilEquiv.toLinearMap =
      H.realWeilEquiv.toLinearMap.comp e.symm.toLinearMap := by
  ext x
  apply e.injective
  have h := LinearMap.congr_fun (H.transport_weil e) (e.symm x)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] using h.symm
end CodexAIGC.MixedHodge.RealHodgeStructure