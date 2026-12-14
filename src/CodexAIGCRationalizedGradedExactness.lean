import CodexAIGCRationalizedMixedStrictness
import CodexAIGCRationalizedMixedSubquotients
import CodexAIGCFieldGradedExactness

/-! Exact sequences of the original finite coefficient modules remain
exact on actual weight and Hodge associated graded quotients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {V U T : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]

namespace RationalizedCoefficientMixedHodgeMorphism
variable {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
  {J : RationalizedCoefficientMixedHodgeStructure R K e T}

def weightGradedLinear (f : RationalizedCoefficientMixedHodgeMorphism H G) (n : ℤ) :
    H.weight.Graded n →ₗ[K] G.weight.Graded n := f.fieldMorphism.gradedLinear n

omit [IsScalarTower R K ℂ] in
theorem weightGradedLinear_exact (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (g : RationalizedCoefficientMixedHodgeMorphism G J)
    (he : Function.Exact f.linear g.linear) (n : ℤ) :
    Function.Exact (f.weightGradedLinear n) (g.weightGradedLinear n) :=
  f.fieldMorphism.gradedLinear_exact g.fieldMorphism
    (Coefficient.baseChange_exact (K:=K) he) n

def hodgeGradedLinear (f : RationalizedCoefficientMixedHodgeMorphism H G) (p : ℤ) :
    H.hodge.Graded p →ₗ[ℂ] G.hodge.Graded p :=
  H.hodge.gradedLinear G.hodge (f.linear.baseChange ℂ) f.preserves_hodge p

omit [IsScalarTower R K ℝ] in
theorem hodgeGradedLinear_exact (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (g : RationalizedCoefficientMixedHodgeMorphism G J)
    (he : Function.Exact f.linear g.linear) (p : ℤ) :
    Function.Exact (f.hodgeGradedLinear p) (g.hodgeGradedLinear p) := by
  letI := Coefficient.real_flat_over_subring R
  letI : Module.Flat R ℂ := Module.Flat.trans R ℝ ℂ
  have hc : Function.Exact (f.linear.baseChange ℂ) (g.linear.baseChange ℂ) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using Module.Flat.lTensor_exact ℂ he
  exact DecreasingFiltration.gradedLinear_exact H.hodge G.hodge J.hodge
    (f.linear.baseChange ℂ) (g.linear.baseChange ℂ) f.preserves_hodge g.preserves_hodge
    hc f.strict_hodge_step g.strict_hodge_step p

end RationalizedCoefficientMixedHodgeMorphism
end CodexAIGC.MixedHodge
