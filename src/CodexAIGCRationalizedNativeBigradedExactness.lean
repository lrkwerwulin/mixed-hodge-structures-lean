import CodexAIGCRationalizedGradedExactness
import CodexAIGCNativeMixedHodgeNumbers

/-! Exactness on the original complex carrier's twice-graded quotient,
using the verified canonical comparisons with actual field graded maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {V U T : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]
  {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
  {J : RationalizedCoefficientMixedHodgeStructure R K e T}

def nativeBigradedLinear (f : RationalizedCoefficientMixedHodgeMorphism H G) (n p : ℤ) :
    (H.nativeGradedHodge n).Graded p →ₗ[ℂ] (G.nativeGradedHodge n).Graded p :=
  (G.nativeDoubleGradedEquiv n p).symm.toLinearMap.comp
    ((f.fieldMorphism.bigradedLinear n p).comp
      (H.nativeDoubleGradedEquiv n p).toLinearMap)

omit [IsScalarTower R K ℝ] in
@[simp] theorem nativeBigradedLinear_comparison
    (f : RationalizedCoefficientMixedHodgeMorphism H G) (n p : ℤ)
    (x : (H.nativeGradedHodge n).Graded p) :
    G.nativeDoubleGradedEquiv n p (f.nativeBigradedLinear n p x) =
      f.fieldMorphism.bigradedLinear n p (H.nativeDoubleGradedEquiv n p x) := by
  simp only [nativeBigradedLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

theorem nativeBigradedLinear_exact (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (g : RationalizedCoefficientMixedHodgeMorphism G J)
    (he : Function.Exact f.linear g.linear) (n p : ℤ) :
    Function.Exact (f.nativeBigradedLinear n p) (g.nativeBigradedLinear n p) := by
  apply Function.Exact.of_ladder_linearEquiv_of_exact
    (f₁₂ := f.fieldMorphism.bigradedLinear n p)
    (f₂₃ := g.fieldMorphism.bigradedLinear n p)
    (g₁₂ := f.nativeBigradedLinear n p)
    (g₂₃ := g.nativeBigradedLinear n p)
    (e₁ := (H.nativeDoubleGradedEquiv n p).symm)
    (e₂ := (G.nativeDoubleGradedEquiv n p).symm)
    (e₃ := (J.nativeDoubleGradedEquiv n p).symm)
  · ext x
    simp only [nativeBigradedLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  · ext x
    simp only [nativeBigradedLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  · exact f.fieldMorphism.bigradedLinear_exact g.fieldMorphism
      (Coefficient.baseChange_exact (K:=K) he) n p

end CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
