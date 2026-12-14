import CodexAIGCFieldMixedHodgeStructure
import CodexAIGCCoefficientPureCriterion

/-! Actual weight-graded morphisms for mixed structures over an arbitrary
real coefficient field. Filtration preservation is derived through the
true numerator inclusions and quotient projections. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldMixedHodgeMorphism
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U}

def gradedNumerator (f : FieldMixedHodgeMorphism H G) (n : ℤ) :
    H.weight.step n →ₗ[K] G.weight.step n :=
  numeratorMap (H.weight.step n) (G.weight.step n) f.linear
    (fun x hx => f.weight_preserves n ⟨x,hx,rfl⟩)

theorem gradedNumerator_complex_inclusion (f : FieldMixedHodgeMorphism H G) (n : ℤ) :
    ((G.weight.step n).subtype.baseChange ℂ).comp ((f.gradedNumerator n).baseChange ℂ)=
      (f.linear.baseChange ℂ).comp ((H.weight.step n).subtype.baseChange ℂ) := by
  ext z
  rfl

theorem gradedLinear_complex_projection (f : FieldMixedHodgeMorphism H G) (n : ℤ) :
    ((f.gradedLinear n).baseChange ℂ).comp ((H.weight.gradedDenominator n).mkQ.baseChange ℂ)=
      ((G.weight.gradedDenominator n).mkQ.baseChange ℂ).comp
        ((f.gradedNumerator n).baseChange ℂ) := by
  ext z
  rfl

theorem gradedLinear_hodge_preserves (f : FieldMixedHodgeMorphism H G) (n : ℤ) :
    (H.graded n).hodge.Preserves (G.graded n).hodge ((f.gradedLinear n).baseChange ℂ) := by
  intro p
  rw [H.graded_hodge_step,G.graded_hodge_step,
    inducedFieldGradedHodge_step,inducedFieldGradedHodge_step]
  rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨(f.gradedNumerator n).baseChange ℂ x,?_,?_⟩
  · change (G.weight.step n).subtype.baseChange ℂ
      ((f.gradedNumerator n).baseChange ℂ x)∈G.hodge.step p
    rw [← LinearMap.comp_apply,f.gradedNumerator_complex_inclusion,LinearMap.comp_apply]
    exact f.hodge_preserves p ⟨(H.weight.step n).subtype.baseChange ℂ x,hx,rfl⟩
  · exact (LinearMap.congr_fun (f.gradedLinear_complex_projection n) x).symm

def graded (f : FieldMixedHodgeMorphism H G) (n : ℤ) :
    CoefficientHodgeMorphism (H.graded n) (G.graded n) :=
  CoefficientHodgeMorphism.ofFiltered n (H.graded_isWeight n) (G.graded_isWeight n)
    (f.gradedLinear n) (f.gradedLinear_hodge_preserves n)

@[simp] theorem graded_linear (f : FieldMixedHodgeMorphism H G) (n : ℤ) :
    (f.graded n).linear=f.gradedLinear n := rfl

end CodexAIGC.MixedHodge.FieldMixedHodgeMorphism
