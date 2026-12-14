import CodexAIGCGeneralMixedEOneScalarCoherence
import CodexAIGCGenericEOneAugmentedIncoming

/-! Prepared, unverified true tensor-scalar E1 differential square. It is
derived from the genuine κ/counit augmented square and the actual native
tensor dictionary, rather than inserted as an MHC condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eOneScalarEquiv_incoming (a n : ℤ) :
    (H.eOneScalarEquiv a n).toLinearMap.comp
      ((H.rationalized.weighted.spectralIncoming 1 a n).baseChange ℂ) =
    (H.native.bifiltered.toWeightedCochainComplex.spectralIncoming 1 a n).comp
      (H.eOneScalarEquiv (a+1) (n-1)).toLinearMap := by
  let f := algebraMap (CanonicalRationalization.Carrier R) ℂ
  let E := ModuleCat.extendScalars f
  let d := ModuleCat.ofHom (H.rationalized.weighted.spectralIncoming 1 a n)
  let dC := ModuleCat.ofHom (H.native.bifiltered.toWeightedCochainComplex.spectralIncoming 1 a n)
  let dB := ModuleCat.ofHom ((H.rationalized.weighted.spectralIncoming 1 a n).baseChange ℂ)
  let u := NativeScalarExtension.tensorEquiv (S:=ℂ)
    (ModuleCat.of (CanonicalRationalization.Carrier R) (H.rationalized.weighted.SpectralPage 1 (a+1) (n-1)))
  let v := NativeScalarExtension.tensorEquiv (S:=ℂ)
    (ModuleCat.of (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage 1 a n))
  let A := BoundedWeightedCochain.augmentedEOneComparison f H.secondComparison (a+1) (n-1)
  let B := BoundedWeightedCochain.augmentedEOneComparison f H.secondComparison a n
  have hn : dB ≫ v.symm.toModuleIso.hom = u.symm.toModuleIso.hom ≫ E.map d := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply v.injective
    have hx := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ) d (u.symm x)
    change v ((E.map d).hom (u.symm x)) = dB.hom (u (u.symm x)) at hx
    rw [LinearEquiv.apply_symm_apply] at hx
    change v (v.symm (dB.hom x)) = v ((E.map d).hom (u.symm x))
    rw [LinearEquiv.apply_symm_apply]
    exact hx.symm
  have h1 := congrArg (fun g => dB ≫ g) (H.eOneScalarEquiv_asAugmentation a n)
  have h2 := congrArg (fun g => g ≫ B) hn
  have h3 := congrArg (fun g => u.symm.toModuleIso.hom ≫ g)
    (BoundedWeightedCochain.augmentedEOneComparison_incoming f H.secondComparison a n)
  have h4 := congrArg (fun g => g ≫ dC) (H.eOneScalarEquiv_asAugmentation (a+1) (n-1))
  have he : dB ≫ ModuleCat.ofHom (H.eOneScalarEquiv a n).toLinearMap =
      ModuleCat.ofHom (H.eOneScalarEquiv (a+1) (n-1)).toLinearMap ≫ dC :=
    h1.trans (h2.trans (h3.trans h4.symm))
  exact congrArg ModuleCat.Hom.hom he

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex