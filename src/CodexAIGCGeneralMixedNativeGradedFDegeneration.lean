import CodexAIGCGeneralMixedNativeFStrictness
import CodexAIGCGeneralMixedNativeDegeneration
import CodexAIGCGradedFiltrationDifferentials

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativeHigherDifferential_eq_zero (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    H.native.bifiltered.toWeightedCochainComplex.spectralDifferential r a n = 0 :=
  (H.nativeSpectralDifferentials_vanish_from_two r hr a n).1

def nativeGradedHodgeSpectralPageEquiv (p : ℤ) (r : ℕ) (a n : ℤ) :
    GradedQuotient ((H.native.bifiltered.pageInductiveFiltration r a n).step p)
      ((H.native.bifiltered.pageInductiveFiltration r a n).step (p+1)) ≃ₗ[ℂ]
        (H.native.bifiltered.gradedFiltrationComplex p).SpectralPage r a n :=
  H.native.bifiltered.gradedFiltrationPageEquiv p r
    (fun s _ => H.nativePageDifferentialStrict_all s) a n

/-- The actual quotient GrF differential is zero, rather than assumed zero. -/
theorem actualGradedInductiveHigherDifferential_eq_zero (p : ℤ) (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    H.native.bifiltered.gradedInductivePageDifferential p r
      (H.nativePageDifferentialStrict_all r) a n=0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (relativeSubspace
    ((H.native.bifiltered.pageInductiveFiltration r a n).step p)
    ((H.native.bifiltered.pageInductiveFiltration r a n).step (p+1))).mkQ_surjective z
  change gradedClass _ _ (numeratorMap _ _ _ _ x)=0
  have hz : numeratorMap
      ((H.native.bifiltered.pageInductiveFiltration r a n).step p)
      ((H.native.bifiltered.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step p)
      (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential r a n)
      (fun y _ => by
        rw [H.nativeHigherDifferential_eq_zero r hr a n,LinearMap.zero_apply]
        exact Submodule.zero_mem _) x=0 := by
    apply Subtype.ext
    change H.native.bifiltered.toWeightedCochainComplex.spectralDifferential r a n x=0
    rw [H.nativeHigherDifferential_eq_zero r hr a n,LinearMap.zero_apply]
  rw [hz,map_zero]

/-- Peters--Steenbrink 3.18II(v), general real-subring coefficient non-sheaf specialization:
the genuine W spectral sequence of GrF_p(K_C) has zero differentials for r≥2. -/
theorem actualGradedFHigherDifferential_eq_zero (p : ℤ) (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    (H.native.bifiltered.gradedFiltrationComplex p).spectralDifferential r a n=0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (H.nativeGradedHodgeSpectralPageEquiv p r a n).surjective z
  have h := congrArg (fun f => f x)
    (H.native.bifiltered.gradedFiltrationPageEquiv_differential p r
      (fun s _ => H.nativePageDifferentialStrict_all s)
      (H.nativePageDifferentialStrict_all r) a n)
  rw [H.actualGradedInductiveHigherDifferential_eq_zero p r hr a n] at h
  simpa [nativeGradedHodgeSpectralPageEquiv] using h.symm

theorem actualGradedFHigherIncoming_eq_zero (p : ℤ) (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    (H.native.bifiltered.gradedFiltrationComplex p).spectralIncoming r a n=0 := by
  rw [WeightedCochainComplex.spectralIncoming_eq_differentialTo]
  unfold WeightedCochainComplex.spectralDifferentialTo
  rw [H.actualGradedFHigherDifferential_eq_zero p r hr,LinearMap.comp_zero]

/-- Actual pages of the GrF W-spectral sequence identify canonically with E2. -/
def actualGradedFPageEquivETwo (p : ℤ) : (m : ℕ) → (a n : ℤ) →
    (H.native.bifiltered.gradedFiltrationComplex p).SpectralPage (m+2) a n ≃ₗ[ℂ]
      (H.native.bifiltered.gradedFiltrationComplex p).SpectralPage 2 a n
  | 0,a,n => LinearEquiv.refl ℂ _
  | m+1,a,n =>
    ((H.native.bifiltered.gradedFiltrationComplex p).zeroNextPageEquiv (m+2) a n
      (H.actualGradedFHigherDifferential_eq_zero p (m+2) (by omega) a n)
      (H.actualGradedFHigherIncoming_eq_zero p (m+2) (by omega) a n)).trans
        (actualGradedFPageEquivETwo p m a n)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
