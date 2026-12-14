import CodexAIGCGeneralMixedEOneAugmentationCoherence
import CodexAIGCGeneralMixedEOneComparison
import CodexAIGCNativeScalarExtensionTensor

/-! Prepared, unverified identification of the constructed tensor E1
comparison with the genuine κ/counit augmentation. No comparison equality,
filtration square or differential preservation is supplied as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eOneScalarEquiv_asAugmentation (a n : ℤ) :
    ModuleCat.ofHom (H.eOneScalarEquiv a n).toLinearMap =
      (NativeScalarExtension.tensorEquiv (S:=ℂ)
        (ModuleCat.of (CanonicalRationalization.Carrier R)
          (H.rationalized.weighted.SpectralPage 1 a n))).symm.toModuleIso.hom ≫
        BoundedWeightedCochain.augmentedEOneComparison
          (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison a n := by
  let f := algebraMap (CanonicalRationalization.Carrier R) ℂ
  let E := ModuleCat.extendScalars f
  let A := ModuleCat.of (CanonicalRationalization.Carrier R)
    (H.rationalized.weighted.SpectralPage 1 a n)
  let B := (H.rationalized.weighted.weightGraded a).homology n
  let e := H.rationalized.weighted.eOneComplexHomologyIso a n
  let t := H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n
  let u := NativeScalarExtension.tensorEquiv (S:=ℂ) A
  let v := NativeScalarExtension.tensorEquiv (S:=ℂ) B
  let g := (WeightedSourceComparison.graded H.rationalized H.native H.secondComparison a).augmentedCohomologyMap
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat
        (K:=CanonicalRationalization.Carrier R)) n
  have hn : u.symm.toModuleIso.hom ≫ E.map e.hom =
      ModuleCat.ofHom (e.toLinearEquiv.baseChange (CanonicalRationalization.Carrier R) ℂ).toLinearMap ≫
        v.symm.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply v.injective
    have hx := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ) e.hom (u.symm x)
    change v ((E.map e.hom).hom (u.symm x)) =
      (e.toLinearEquiv.baseChange (CanonicalRationalization.Carrier R) ℂ) (u (u.symm x)) at hx
    rw [LinearEquiv.apply_symm_apply] at hx
    change v ((E.map e.hom).hom (u.symm x)) =
      v (v.symm ((e.toLinearEquiv.baseChange (CanonicalRationalization.Carrier R) ℂ) x))
    rw [LinearEquiv.apply_symm_apply]
    exact hx
  have hc := WeightedSourceComparison.eOneAugmentation_coherence H.secondComparison a n
  apply (cancel_mono t.hom).mp
  calc
    ModuleCat.ofHom (H.eOneScalarEquiv a n).toLinearMap ≫ t.hom =
        ModuleCat.ofHom (e.toLinearEquiv.baseChange (CanonicalRationalization.Carrier R) ℂ).toLinearMap ≫
          v.symm.toModuleIso.hom ≫ g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change t.toLinearEquiv (t.toLinearEquiv.symm
        (FieldCoefficientHodgeComplexData.cohomologyEquiv
          (WeightedSourceComparison.graded H.rationalized H.native H.secondComparison a)
          (H.secondComparison_graded_iso a) n
            ((e.toLinearEquiv.baseChange (CanonicalRationalization.Carrier R) ℂ) x))) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    _ = (u.symm.toModuleIso.hom ≫ E.map e.hom) ≫ g := by
      exact (congrArg (fun h => h ≫ g) hn).symm
    _ = u.symm.toModuleIso.hom ≫
        BoundedWeightedCochain.augmentedEOneComparison f H.secondComparison a n ≫ t.hom := by
      exact (congrArg (fun h => u.symm.toModuleIso.hom ≫ h) hc)
    _ = (u.symm.toModuleIso.hom ≫
        BoundedWeightedCochain.augmentedEOneComparison f H.secondComparison a n) ≫ t.hom :=
      (Category.assoc _ _ _).symm

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex