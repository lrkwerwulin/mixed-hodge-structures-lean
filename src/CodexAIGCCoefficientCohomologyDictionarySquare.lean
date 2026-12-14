import CodexAIGCCoefficientCohomologyPureTransport

/-! Prepared, unverified: the native scalar-extension augmentation square
implies the square for genuine complex tensor cohomology dictionaries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldCoefficientHodgeComplexData
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {X X' : BoundedCochain (ModuleCat K)} {Y Y' : NativeFilteredCochain ℂ}

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem cohomologyEquiv_square_of_augmentation_square
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) X Y.toBounded)
    (a' : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) X' Y'.toBounded)
    (ha : a.IsAugmentedPseudoIso (complex_algebraMap_flat (K:=K)))
    (ha' : a'.IsAugmentedPseudoIso (complex_algebraMap_flat (K:=K)))
    (n : ℤ) (eK : X.complex.homology n ≃ₗ[K] X'.complex.homology n)
    (eC : Y.complex.homology n ≃ₗ[ℂ] Y'.complex.homology n)
    (hs : ∀ x, eC (a.augmentedCohomologyMap (complex_algebraMap_flat (K:=K)) n x) =
      a'.augmentedCohomologyMap (complex_algebraMap_flat (K:=K)) n
        ((ModuleCat.extendScalars (algebraMap K ℂ)).map (ModuleCat.ofHom eK.toLinearMap) x)) :
    ∀ x, eC (cohomologyEquiv a ha n x) =
      cohomologyEquiv a' ha' n (eK.toLinearMap.baseChange ℂ x) := by
  intro x
  let E := NativeScalarExtension.tensorEquiv (S:=ℂ) (X.complex.homology n)
  let E' := NativeScalarExtension.tensorEquiv (S:=ℂ) (X'.complex.homology n)
  have ht : (ModuleCat.extendScalars (algebraMap K ℂ)).map (ModuleCat.ofHom eK.toLinearMap)
      (E.symm x) = E'.symm (eK.toLinearMap.baseChange ℂ x) := by
    apply E'.injective
    rw [E'.apply_symm_apply]
    have hn := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
      (ModuleCat.ofHom eK.toLinearMap) (E.symm x)
    change E' ((ModuleCat.extendScalars (algebraMap K ℂ)).map
      (ModuleCat.ofHom eK.toLinearMap) (E.symm x)) =
      eK.toLinearMap.baseChange ℂ (E (E.symm x)) at hn
    rw [E.apply_symm_apply] at hn
    exact hn
  change eC (a.augmentedCohomologyMap (complex_algebraMap_flat (K:=K)) n (E.symm x)) =
    a'.augmentedCohomologyMap (complex_algebraMap_flat (K:=K)) n
      (E'.symm (eK.toLinearMap.baseChange ℂ x))
  rw [← ht]
  exact hs (E.symm x)

end CodexAIGC.MixedHodge.FieldCoefficientHodgeComplexData
