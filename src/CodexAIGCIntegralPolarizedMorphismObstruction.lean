import CodexAIGCIntegralPolarizationExample
noncomputable section
namespace CodexAIGC.MixedHodge.IntegralPolarizationExample
/-- The polarized integral pairing itself is not a perfect lattice pairing. -/
theorem form_not_surjective : ¬ Function.Surjective form := by
  intro hs
  obtain ⟨z,hz⟩ := hs (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  have he := LinearMap.congr_fun hz 1
  simp only [form_apply,LinearMap.id_apply] at he
  omega
/-- Multiplication by two is an actual morphism of the polarized weight-zero structures. -/
def twoMorphism : CoefficientHodgeMorphism hodge hodge where
  linear := IntegralPolarizationObstruction.twoMap
  preserves := by
    intro i
    by_cases hi : i=(0,0)
    · simp [hodge,RealHodgeStructure.concentratedZero,hi]
    · simp [hodge,RealHodgeStructure.concentratedZero,hi]
theorem twoMorphism_injective : Function.Injective twoMorphism.linear :=
  IntegralPolarizationObstruction.twoMap_injective
theorem twoMorphism_not_surjective : ¬ Function.Surjective twoMorphism.linear :=
  IntegralPolarizationObstruction.twoMap_not_surjective
theorem twoMorphism_no_retraction (r : CoefficientHodgeMorphism hodge hodge) :
    r.comp twoMorphism ≠ CoefficientHodgeMorphism.id hodge := by
  intro he
  have hl := congrArg CoefficientHodgeMorphism.linear he
  exact IntegralPolarizationObstruction.twoMap_no_retraction r.linear hl
end CodexAIGC.MixedHodge.IntegralPolarizationExample