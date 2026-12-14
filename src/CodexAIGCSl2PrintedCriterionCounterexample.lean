import CodexAIGCSl2PolynomialPrimitiveGenerator

/-! An actual degree-one polynomial representation disproves the printed
exponent μ+1 in Corollary 1.23: the primitive generator has μ=-1, so that
exponent is zero and L^0(x)=x≠0. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

theorem printed_primitive_criterion_counterexample :
    ∃ x : Homogeneous 1,x≠0 ∧ ⁅b,x⁆=-(1:ℝ) • x ∧ ⁅lambda,x⁆=0 ∧ -(1:ℝ)≤0 ∧
      ((raising (V := Homogeneous 1) ell)^0) x≠0 := by
  refine ⟨generator 1,generator_ne_zero 1,(by simpa using generator_grading 1),generator_lowering 1,
    neg_nonpos.mpr zero_le_one,?_⟩
  simpa only [pow_zero,Module.End.one_apply] using generator_ne_zero 1

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

