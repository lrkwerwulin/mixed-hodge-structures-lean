import CodexAIGCGeneralMixedZeroShortScalar
import CodexAIGCGenericNextPageTensorQuotient

/-! Genuine next-page stability commutes with the actual scalar κ/counit
comparison whenever the two original field differentials vanish. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem vanishingNextPage_scalar_square (t : ℕ) (a n : ℤ)
    (hd : H.rationalized.weighted.spectralDifferential (t+1) a n = 0)
    (hi : H.rationalized.weighted.spectralIncoming (t+1) a n = 0) :
    let K := CanonicalRationalization.Carrier R
    let hdC := H.native_positive_differential_eq_zero t a n hd
    let hiC := H.native_positive_incoming_eq_zero t a n hi
    (H.native.bifiltered.toWeightedCochainComplex.vanishingNextPageEquiv
      (t+1) a n hdC hiC).toLinearMap.comp (H.positivePageScalarEquiv (t+1) a n).toLinearMap =
    (H.positivePageScalarEquiv t a n).toLinearMap.comp
      ((H.rationalized.weighted.vanishingNextPageEquiv (t+1) a n hd hi).baseChange K ℂ).toLinearMap := by
  let K := CanonicalRationalization.Carrier R
  let hf := FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K)
  letI := extendScalars_preservesHomology (algebraMap K ℂ) hf
  let hdC := H.native_positive_differential_eq_zero t a n hd
  let hiC := H.native_positive_incoming_eq_zero t a n hi
  let U := H.native.bifiltered.toWeightedCochainComplex.pageShortComplex (t+1) a n
  let e := H.rationalized.weighted.nextPageEquiv (t+1) a n
  let z := H.rationalized.weighted.vanishingPageCohomologyEquiv (t+1) a n hd hi
  let q := H.native.bifiltered.toWeightedCochainComplex.nextPageHomologyIso (t+1) a n
  have hD (y : H.native.bifiltered.toWeightedCochainComplex.SpectralPage ((t+1)+1) a n) :
      H.native.bifiltered.toWeightedCochainComplex.vanishingNextPageEquiv (t+1) a n hdC hiC y =
      ModuleShortHomologyClasses.zeroShortHomologyEquiv U hiC hdC (q.toLinearEquiv y) := by
    change _ = (H.native.bifiltered.toWeightedCochainComplex.vanishingPageCohomologyEquiv
      (t+1) a n hdC hiC)
      (U.moduleCatHomologyIso.toLinearEquiv
        (U.moduleCatHomologyIso.toLinearEquiv.symm
          (H.native.bifiltered.toWeightedCochainComplex.nextPageEquiv (t+1) a n y)))
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hK (x : ℂ ⊗[K] H.rationalized.weighted.PageCohomology (t+1) a n) :
      ((H.rationalized.weighted.vanishingNextPageEquiv (t+1) a n hd hi).baseChange K ℂ)
        ((e.symm.baseChange K ℂ) x) = (z.baseChange K ℂ) x := by
    change ((e.trans z).baseChange K ℂ) ((e.symm.baseChange K ℂ) x) = _
    rw [LinearEquiv.baseChange_trans,LinearEquiv.baseChange_symm,
      LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (e.symm.baseChange K ℂ).surjective y
  have hq := LinearMap.congr_fun
    (BoundedWeightedCochain.augmentedNextPage_tensor_quotient_square hf H.secondComparison t a n) x
  have ht := congrArg q.toLinearEquiv hq
  change q.toLinearEquiv (H.positivePageScalarEquiv (t+1) a n ((e.symm.baseChange K ℂ) x)) =
    q.toLinearEquiv (q.toLinearEquiv.symm
      ((ShortComplex.homologyMap (BoundedWeightedCochain.augmentedSpectralShortComparison
        (algebraMap K ℂ) H.secondComparison t a n)).hom
        (ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf
          (H.rationalized.weighted.pageShortComplex (t+1) a n) x))) at ht
  rw [LinearEquiv.apply_symm_apply] at ht
  change H.native.bifiltered.toWeightedCochainComplex.vanishingNextPageEquiv (t+1) a n hdC hiC
      (H.positivePageScalarEquiv (t+1) a n ((e.symm.baseChange K ℂ) x)) =
    H.positivePageScalarEquiv t a n
      (((H.rationalized.weighted.vanishingNextPageEquiv (t+1) a n hd hi).baseChange K ℂ)
        ((e.symm.baseChange K ℂ) x))
  rw [hD,hK,ht]
  exact LinearMap.congr_fun (H.zeroSpectralShort_scalar_square t a n hd hi) x

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
