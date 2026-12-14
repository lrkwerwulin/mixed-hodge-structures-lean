import CodexAIGCNativeCoefficientGradedComparison
import CodexAIGCRationalizedGradedExactness

/-! The original complexified R-linear map induces the genuine native
weight-quotient map; its canonical comparison square commutes. -/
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

theorem preserves_complexWeight (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (n : ℤ) : (H.complexWeight.step n).map (f.linear.baseChange ℂ) ≤ G.complexWeight.step n := by
  rintro y ⟨x,hx,rfl⟩
  change coefficientFieldComplexEquiv.symm (f.linear.baseChange ℂ x) ∈
    G.fieldHodge.weight.fieldComplexify.step n
  rw [coefficientFieldComplexEquiv_symm_naturality (K:=K)]
  exact f.fieldMorphism.weight_complex_map_le n
    ⟨coefficientFieldComplexEquiv.symm x,hx,rfl⟩

def nativeWeightGradedLinear (f : RationalizedCoefficientMixedHodgeMorphism H G) (n : ℤ) :
    H.complexWeight.Graded n →ₗ[ℂ] G.complexWeight.Graded n :=
  gradedMap _ _ _ _ (f.linear.baseChange ℂ)
    (fun x hx => f.preserves_complexWeight n ⟨x,hx,rfl⟩)
    (fun x hx => f.preserves_complexWeight (n-1) ⟨x,hx,rfl⟩)

theorem nativeWeightGradedLinear_comparison
    (f : RationalizedCoefficientMixedHodgeMorphism H G) (n : ℤ)
    (x : H.complexWeight.Graded n) :
    G.nativeWeightGradedEquiv n (f.nativeWeightGradedLinear n x) =
      (f.fieldMorphism.gradedLinear n).baseChange ℂ (H.nativeWeightGradedEquiv n x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    change G.nativeWeightGradedEquiv n (gradedMap _ _ _ _ _ _ _ (gradedClass _ _ z)) =
      (f.fieldMorphism.gradedLinear n).baseChange ℂ
        (H.nativeWeightGradedEquiv n (gradedClass _ _ z))
    rw [gradedMap_class,G.nativeWeightGradedEquiv_class,H.nativeWeightGradedEquiv_class,
      f.fieldMorphism.weightProjection_naturality]
    congr 1
    apply Subtype.ext
    exact coefficientFieldComplexEquiv_symm_naturality (K:=K) f.linear z.val

end CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
