import CodexAIGCFiltrationSpectralDegeneration
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
variable {K : Type v} [Field K] (C : WeightedCochainComplex.{u} K)

theorem spectralIncoming_eq_zero_of_strict
    (hstrict : ∀ n a : ℤ, ((C.weight n).step a).map (C.complex.d n (n+1)).hom=
      LinearMap.range (C.complex.d n (n+1)).hom ⊓ (C.weight (n+1)).step a)
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) : C.spectralIncoming r a n=0 := by
  rw [C.spectralIncoming_eq_differentialTo]
  unfold spectralDifferentialTo
  rw [C.spectralDifferential_eq_zero_of_strict hstrict r hr,LinearMap.comp_zero]

def zeroPageCohomologyEquiv (r : ℕ) (a n : ℤ)
    (hd : C.spectralDifferential r a n=0) (hi : C.spectralIncoming r a n=0) :
    C.PageCohomology r a n ≃ₗ[K] C.SpectralPage r a n :=
  ((LinearMap.range (C.pageIncomingToCycles r a n)).quotEquivOfEqBot (by
    have hf : C.pageIncomingToCycles r a n=0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change C.spectralIncoming r a n x=0
      rw [hi,LinearMap.zero_apply]
    rw [hf,LinearMap.range_zero])).trans
      (LinearEquiv.ofBijective (C.pageCycles r a n).subtype (by
        constructor
        · exact Subtype.val_injective
        · intro x
          exact ⟨⟨x,by
            change C.spectralDifferential r a n x=0
            rw [hd,LinearMap.zero_apply]⟩,rfl⟩))

def zeroNextPageEquiv (r : ℕ) (a n : ℤ)
    (hd : C.spectralDifferential r a n=0) (hi : C.spectralIncoming r a n=0) :
    C.SpectralPage (r+1) a n ≃ₗ[K] C.SpectralPage r a n :=
  (C.nextPageEquiv r a n).trans (C.zeroPageCohomologyEquiv r a n hd hi)

end CodexAIGC.MixedHodge.WeightedCochainComplex
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

theorem filtrationSpectralIncoming_eq_zero_of_all_pages
    (hstrict : ∀ r : ℕ, C.PageDifferentialStrict r)
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) : C.filtrationSpectralComplex.spectralIncoming r a n=0 := by
  apply C.filtrationSpectralComplex.spectralIncoming_eq_zero_of_strict
  · intro n a
    have h := C.incomingDifferential_filtration_strict_of_all_pages hstrict (n+1) (-a)
    rw [show n+1-1=n by omega] at h
    exact h
  · exact hr

/-- Canonical actual identifications of all F spectral pages with E1. -/
def filtrationSpectralPageEquivEOne (hstrict : ∀ r : ℕ, C.PageDifferentialStrict r) :
    (m : ℕ) → (a n : ℤ) →
      C.filtrationSpectralComplex.SpectralPage (m+1) a n ≃ₗ[K]
        C.filtrationSpectralComplex.SpectralPage 1 a n
  | 0,a,n => LinearEquiv.refl K _
  | m+1,a,n =>
    (C.filtrationSpectralComplex.zeroNextPageEquiv (m+1) a n
      (C.filtrationSpectralDifferential_eq_zero_of_all_pages hstrict (m+1) (by omega) a n)
      (C.filtrationSpectralIncoming_eq_zero_of_all_pages hstrict (m+1) (by omega) a n)).trans
        (filtrationSpectralPageEquivEOne hstrict m a n)

end CodexAIGC.MixedHodge.BifilteredCochainComplex
