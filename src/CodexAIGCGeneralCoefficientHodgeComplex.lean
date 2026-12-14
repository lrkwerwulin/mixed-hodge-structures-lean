import CodexAIGCNativeScalarExtensionTensor
import CodexAIGCNativeFilteredCochain
import CodexAIGCCanonicalCoefficientFlatness
import CodexAIGCCoefficientAugmentedDerivedComparison
import CodexAIGCSubringHodgeStructure
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace GeneralCoefficientHodgeComplexData
variable {R : Subring ℝ} [CanonicalRationalization.HasField R]
  {X : BoundedCochain (ModuleCat R)} {Y : NativeFilteredCochain ℂ}

/-- The actual comparison on cohomology, starting from the original tensor
carrier, not from an assumed identification of two module dictionaries. -/
def cohomologyEquiv (a : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) X Y.toBounded)
    (ha : a.IsAugmentedPseudoIso (CanonicalRationalization.complex_algebraMap_flat R)) (n : ℤ) :
    ℂ ⊗[R] (X.complex.homology n) ≃ₗ[ℂ] Y.complex.homology n := by
  letI := ha n
  exact (NativeScalarExtension.tensorEquiv (S:=ℂ) (X.complex.homology n)).symm.trans
    (asIso (a.augmentedCohomologyMap (CanonicalRationalization.complex_algebraMap_flat R) n)).toLinearEquiv

/-- The filtration is the genuine native induced cycle/quotient filtration,
pulled back through the actual augmented comparison and realification map. -/
def realInducedFiltration
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) X Y.toBounded)
    (ha : a.IsAugmentedPseudoIso (CanonicalRationalization.complex_algebraMap_flat R)) (n : ℤ) :
    DecreasingFiltration ℂ (RealComplexification.Carrier (ℝ ⊗[R] (X.complex.homology n))) :=
  let e := CoefficientRealification.complexEquiv.trans (cohomologyEquiv a ha n)
  (Y.cohomologyFiltration n).comap e.toLinearMap e.injective
end GeneralCoefficientHodgeComplexData

/-- Non-sheaf Definition 2.32 in the explicitly real-subring coefficient scope.
Finite generation concerns the ORIGINAL R-cohomology, never the terms.
Purity of its actual comparison-induced filtration is the defining Hodge
complex condition; no total mixed Hodge structure or splitting is asserted.

Source scope: printed 2.1 uses subrings of ℝ, while printed 2.32 allows
subrings of ℂ. This realification frontend covers the actual real-subring
case, including ℤ and ℚ; it does not resolve that broader source convention. -/
structure GeneralCoefficientHodgeComplex (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (weight : ℤ) where
  source : BoundedCochain (ModuleCat R)
  native : NativeFilteredCochain ℂ
  differential_strict : native.DifferentialStrict
  comparison : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) source native.toBounded
  comparison_iso : comparison.IsAugmentedPseudoIso (CanonicalRationalization.complex_algebraMap_flat R)
  cohomology_finite : ∀ n : ℤ, Module.Finite R (source.complex.homology n)
  cohomology_pure : ∀ n : ℤ, IsRealPure (weight+n)
    (GeneralCoefficientHodgeComplexData.realInducedFiltration comparison comparison_iso n)
end CodexAIGC.MixedHodge