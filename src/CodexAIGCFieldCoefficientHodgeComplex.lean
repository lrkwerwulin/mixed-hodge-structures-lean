import CodexAIGCGeneralHodgeComplexCohomology

/-! A genuine field-coefficient non-sheaf Hodge complex. This separates the
field-valued graded condition in Definition 3.13 from original-R modules.
Purity is the defining Hodge-complex condition on actual native induced F.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace FieldCoefficientHodgeComplexData
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {X : BoundedCochain (ModuleCat K)} {Y : NativeFilteredCochain ℂ}

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complex_algebraMap_flat : (algebraMap K ℂ).Flat := by
  letI : Module.Free K ℂ := Module.Free.of_divisionRing K ℂ
  letI : Module.Flat K ℂ := Module.Flat.of_free
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

def cohomologyEquiv
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) X Y.toBounded)
    (ha : a.IsAugmentedPseudoIso (complex_algebraMap_flat (K:=K))) (n : ℤ) :
    ℂ ⊗[K] (X.complex.homology n) ≃ₗ[ℂ] Y.complex.homology n := by
  letI := ha n
  exact (NativeScalarExtension.tensorEquiv (S:=ℂ) (X.complex.homology n)).symm.trans
    (asIso (a.augmentedCohomologyMap (complex_algebraMap_flat (K:=K)) n)).toLinearEquiv

def realInducedFiltration
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) X Y.toBounded)
    (ha : a.IsAugmentedPseudoIso (complex_algebraMap_flat (K:=K))) (n : ℤ) :
    DecreasingFiltration ℂ (RealComplexification.Carrier (ℝ ⊗[K] (X.complex.homology n))) :=
  let e := CoefficientRealification.complexEquiv.trans (cohomologyEquiv a ha n)
  (Y.cohomologyFiltration n).comap e.toLinearMap e.injective
end FieldCoefficientHodgeComplexData

structure FieldCoefficientHodgeComplex (K : Type) [Field K] [Algebra K ℝ]
    [Algebra K ℂ] [IsScalarTower K ℝ ℂ] (weight : ℤ) where
  source : BoundedCochain (ModuleCat K)
  native : NativeFilteredCochain ℂ
  differential_strict : native.DifferentialStrict
  comparison : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) source native.toBounded
  comparison_iso : comparison.IsAugmentedPseudoIso
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K))
  cohomology_finite : ∀ n, Module.Finite K (source.complex.homology n)
  cohomology_pure : ∀ n, IsRealPure (weight+n)
    (FieldCoefficientHodgeComplexData.realInducedFiltration comparison comparison_iso n)
end CodexAIGC.MixedHodge