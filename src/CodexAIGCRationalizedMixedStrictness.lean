import CodexAIGCRationalizedMixedMorphisms
import CodexAIGCFieldMixedStrictness

/-! Strictness on the actual rationalized weight carrier and the actual
original-module complexification, derived from field strictness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K]
  [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower R K ℂ]
  {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
omit [IsScalarTower R K ℂ] in
theorem strict_weight_step (f : RationalizedCoefficientMixedHodgeMorphism H G) (n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange K) (H.weight.step n)
      (G.weight.step n) := f.fieldMorphism.strict_weight_step n

theorem strict_hodge_step (f : RationalizedCoefficientMixedHodgeMorphism H G) (p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ) (H.hodge.step p)
      (G.hodge.step p) := by
  unfold CodexAIGC.FilteredLinearMap.Strict
  apply le_antisymm
  · apply le_inf
    · rintro y ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    · exact f.preserves_hodge p
  · rintro y ⟨hyr,hyF⟩
    obtain ⟨x,hxy⟩ := hyr
    have hye : coefficientFieldComplexEquiv.symm y ∈
        LinearMap.range ((f.linear.baseChange K).baseChange ℂ) := by
      refine ⟨coefficientFieldComplexEquiv.symm x, ?_⟩
      rw [← coefficientFieldComplexEquiv_symm_naturality, hxy]
    obtain ⟨z,hz,hfz⟩ := f.fieldMorphism.lift_hodge_step p hye hyF
    refine ⟨coefficientFieldComplexEquiv z, ?_, ?_⟩
    · change coefficientFieldComplexEquiv.symm (coefficientFieldComplexEquiv z) ∈
        H.fieldHodge.hodge.step p
      simpa using hz
    · apply (coefficientFieldComplexEquiv (R:=R) (K:=K) (V:=U)).symm.injective
      rw [coefficientFieldComplexEquiv_symm_naturality (K:=K)]
      change ((f.linear.baseChange K).baseChange ℂ) z = _ at hfz
      simpa using hfz

end CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
