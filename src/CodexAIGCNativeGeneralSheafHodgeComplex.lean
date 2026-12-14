import CodexAIGCNativeSheafAugmentedComparison
import CodexAIGCNativeSingleFilteredSheafRealization
import CodexAIGCGeneralCoefficientHodgeComplex

/-! Definition 2.32(2), in actual real-subring scope. Finite generation is
on original R-hypercohomology. The induced R-structure uses the actual
raw comparison's canonical mate, not an arbitrary identification. Purity
and derived-F strictness are defining HC conditions, not MHC conclusions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open CategoryTheory NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData
namespace NativeGeneralSheafHodgeComplexData
variable {R : Subring ℝ} [CanonicalRationalization.HasField R] {X : TopCat}
    {C : CochainComplex.Plus (ModuleSheaf R X)} {D : SingleFilteredSheafComplex (X := X)}

def cohomologyEquiv
    (p : SourceLinearSheafComparison X (algebraMap R ℂ) C D.source)
    (hp : ∀ n : ℤ, IsIso (sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
      (CanonicalRationalization.complex_algebraMap_flat R) p n)) (n : ℤ) :
    ℂ ⊗[R] ((hypercohomologyComparisonFunctor X R n).obj C) ≃ₗ[ℂ]
      (hypercohomologyComparisonFunctor X ℂ n).obj D.source := by
  letI := hp n
  exact (NativeScalarExtension.tensorEquiv (S := ℂ)
    ((hypercohomologyComparisonFunctor X R n).obj C)).symm.trans
    (asIso (sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
      (CanonicalRationalization.complex_algebraMap_flat R) p n)).toLinearEquiv

def realInducedFiltration
    (p : SourceLinearSheafComparison X (algebraMap R ℂ) C D.source)
    (hp : ∀ n : ℤ, IsIso (sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
      (CanonicalRationalization.complex_algebraMap_flat R) p n)) (n : ℤ) :
    DecreasingFiltration ℂ (RealComplexification.Carrier
      (ℝ ⊗[R] ((hypercohomologyComparisonFunctor X R n).obj C))) :=
  let e := CoefficientRealification.complexEquiv.trans (cohomologyEquiv p hp n)
  (D.hypercohomologyHodge n).comap e.toLinearMap e.injective

end NativeGeneralSheafHodgeComplexData

structure NativeGeneralSheafHodgeComplex (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (X : TopCat) (weight : ℤ) where
  source : CochainComplex.Plus (ModuleSheaf R X)
  native : SingleFilteredSheafComplex (X := X)
  comparison : SourceLinearSheafComparison X (algebraMap R ℂ) source native.source
  comparison_sheaf_iso : IsIso (sourceLinearSheafAugmentedMorphism X (algebraMap R ℂ)
    (CanonicalRationalization.complex_algebraMap_flat R) comparison)
  comparison_induced_structure : ∀ n : ℤ,
    IsIso (sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
      (CanonicalRationalization.complex_algebraMap_flat R) comparison n)
  cohomology_finite : ∀ n : ℤ,
    Module.Finite R ((hypercohomologyComparisonFunctor X R n).obj source)
  differential_strict : native.godementNative.DifferentialStrict
  cohomology_pure : ∀ n : ℤ, IsRealPure (weight+n)
    (NativeGeneralSheafHodgeComplexData.realInducedFiltration
      comparison comparison_induced_structure n)

end CodexAIGC.MixedHodge