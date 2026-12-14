import CodexAIGCCoefficientHodgeMorphisms

/-! Prepared, unverified strictness on the original complex scalar carrier
of any coefficient Hodge morphism. It is derived from actual real Hodge
strictness and the canonical complexification comparison, with torsion kept. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientHodgeMorphism
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}

theorem strict_hodge_step (f : CoefficientHodgeMorphism H G) (p : ℤ) :
    (H.hodge.step p).map (f.linear.baseChange ℂ) =
      G.hodge.step p ⊓ LinearMap.range (f.linear.baseChange ℂ) := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨f.preserves_hodge p ⟨x,hx,rfl⟩,⟨x,rfl⟩⟩
  · rintro y ⟨hy,x,hxy⟩
    have hrange : CoefficientRealification.complexEquiv.symm y ∈
        LinearMap.range ((f.linear.baseChange ℝ).baseChange ℂ) := by
      refine ⟨CoefficientRealification.complexEquiv.symm x,?_⟩
      rw [← CoefficientRealification.complexEquiv_symm_naturality]
      exact congrArg CoefficientRealification.complexEquiv.symm hxy
    have hreal : CoefficientRealification.complexEquiv.symm y ∈
        (H.realHodge.hodge.step p).map ((f.linear.baseChange ℝ).baseChange ℂ) := by
      rw [f.strict_real_hodge p]
      exact ⟨hy,hrange⟩
    obtain ⟨z,hz,hze⟩ := hreal
    refine ⟨CoefficientRealification.complexEquiv z,?_,?_⟩
    · change CoefficientRealification.complexEquiv.symm
        (CoefficientRealification.complexEquiv z) ∈ H.realHodge.hodge.step p
      rw [LinearEquiv.symm_apply_apply]
      exact hz
    · apply CoefficientRealification.complexEquiv.symm.injective
      rw [CoefficientRealification.complexEquiv_symm_naturality,
        LinearEquiv.symm_apply_apply]
      exact hze

end CodexAIGC.MixedHodge.CoefficientHodgeMorphism