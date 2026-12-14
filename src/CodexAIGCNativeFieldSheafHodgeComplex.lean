import CodexAIGCNativeGeneralSheafHodgeComplex
import CodexAIGCFieldCoefficientHodgeComplex

/-! Prepared, unverified: the actual field-coefficient sheaf HC needed
for the GrW triples in Definition 3.13. It retains K as the coefficient
field, rather than substituting Q or a rational-weight descent condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open CategoryTheory NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData
namespace NativeFieldSheafHodgeComplexData
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
    {X : TopCat} {C : CochainComplex.Plus (ModuleSheaf K X)}
    {D : SingleFilteredSheafComplex (X := X)}

def cohomologyEquiv
    (p : SourceLinearSheafComparison X (algebraMap K ℂ) C D.source)
    (hp : ∀ n : ℤ, IsIso (sourceLinearSheafHypercohomologyMate X (algebraMap K ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := K)) p n)) (n : ℤ) :
    ℂ ⊗[K] ((hypercohomologyComparisonFunctor X K n).obj C) ≃ₗ[ℂ]
      (hypercohomologyComparisonFunctor X ℂ n).obj D.source := by
  letI := hp n
  exact (NativeScalarExtension.tensorEquiv (S := ℂ)
    ((hypercohomologyComparisonFunctor X K n).obj C)).symm.trans
    (asIso (sourceLinearSheafHypercohomologyMate X (algebraMap K ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := K)) p n)).toLinearEquiv

def realInducedFiltration
    (p : SourceLinearSheafComparison X (algebraMap K ℂ) C D.source)
    (hp : ∀ n : ℤ, IsIso (sourceLinearSheafHypercohomologyMate X (algebraMap K ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := K)) p n)) (n : ℤ) :
    DecreasingFiltration ℂ (RealComplexification.Carrier
      (ℝ ⊗[K] ((hypercohomologyComparisonFunctor X K n).obj C))) :=
  let e := CoefficientRealification.complexEquiv.trans (cohomologyEquiv p hp n)
  (D.hypercohomologyHodge n).comap e.toLinearMap e.injective

end NativeFieldSheafHodgeComplexData

structure NativeFieldSheafHodgeComplex (K : Type) [Field K] [Algebra K ℝ]
    [Algebra K ℂ] [IsScalarTower K ℝ ℂ] (X : TopCat) (weight : ℤ) where
  source : CochainComplex.Plus (ModuleSheaf K X)
  native : SingleFilteredSheafComplex (X := X)
  comparison : SourceLinearSheafComparison X (algebraMap K ℂ) source native.source
  comparison_sheaf_iso : IsIso (sourceLinearSheafAugmentedMorphism X (algebraMap K ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := K)) comparison)
  comparison_induced_structure : ∀ n : ℤ,
    IsIso (sourceLinearSheafHypercohomologyMate X (algebraMap K ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := K)) comparison n)
  cohomology_finite : ∀ n : ℤ,
    Module.Finite K ((hypercohomologyComparisonFunctor X K n).obj source)
  differential_strict : native.godementNative.DifferentialStrict
  cohomology_pure : ∀ n : ℤ, IsRealPure (weight+n)
    (NativeFieldSheafHodgeComplexData.realInducedFiltration
      comparison comparison_induced_structure n)

end CodexAIGC.MixedHodge