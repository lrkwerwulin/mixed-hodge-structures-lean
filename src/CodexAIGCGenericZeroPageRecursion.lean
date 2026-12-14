import CodexAIGCGenericSpectralFiltrations

/-! Actual zero-differential page recursion and its filtration dictionary,
over an arbitrary field and without dimension hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GenericZeroPage
variable {K A V U : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

def kernelEquiv (d : V →ₗ[K] U) (hd : d = 0) : LinearMap.ker d ≃ₗ[K] V :=
  LinearEquiv.ofBijective (LinearMap.ker d).subtype (by
    constructor
    · exact Subtype.val_injective
    · intro x
      exact ⟨⟨x,by rw [hd]; rfl⟩,rfl⟩)

def cohomologyEquiv (d : V →ₗ[K] U) (f : A →ₗ[K] LinearMap.ker d)
    (hd : d = 0) (hf : f = 0) :
    (LinearMap.ker d ⧸ LinearMap.range f) ≃ₗ[K] V :=
  ((LinearMap.range f).quotEquivOfEqBot (by rw [hf,LinearMap.range_zero])).trans
    (kernelEquiv d hd)

theorem cohomologyEquiv_projection (d : V →ₗ[K] U)
    (f : A →ₗ[K] LinearMap.ker d) (hd : d = 0) (hf : f = 0) :
    (cohomologyEquiv d f hd hf).toLinearMap.comp (LinearMap.range f).mkQ =
      (LinearMap.ker d).subtype := by
  ext x
  simp [cohomologyEquiv,kernelEquiv]

theorem cohomologyEquiv_subspace (d : V →ₗ[K] U)
    (f : A →ₗ[K] LinearMap.ker d) (hd : d = 0) (hf : f = 0)
    (P : Submodule K V) :
    (P.comap (LinearMap.ker d).subtype).map (LinearMap.range f).mkQ =
      P.comap (cohomologyEquiv d f hd hf).toLinearMap := by
  rw [← cohomologyEquiv_projection d f hd hf,Submodule.comap_comp]
  exact Submodule.map_comap_eq_of_surjective (LinearMap.range f).mkQ_surjective _
end CodexAIGC.MixedHodge.GenericZeroPage

namespace CodexAIGC.MixedHodge.WeightedCochainComplex
variable {K : Type*} [Field K] (C : WeightedCochainComplex K)

theorem pageIncomingToCycles_eq_zero (r : ℕ) (a n : ℤ)
    (hi : C.spectralIncoming r a n = 0) : C.pageIncomingToCycles r a n = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change C.spectralIncoming r a n x = 0
  rw [hi,LinearMap.zero_apply]

def vanishingPageCohomologyEquiv (r : ℕ) (a n : ℤ)
    (hd : C.spectralDifferential r a n = 0) (hi : C.spectralIncoming r a n = 0) :
    C.PageCohomology r a n ≃ₗ[K] C.SpectralPage r a n :=
  GenericZeroPage.cohomologyEquiv _ _ hd (C.pageIncomingToCycles_eq_zero r a n hi)

def vanishingNextPageEquiv (r : ℕ) (a n : ℤ)
    (hd : C.spectralDifferential r a n = 0) (hi : C.spectralIncoming r a n = 0) :
    C.SpectralPage (r+1) a n ≃ₗ[K] C.SpectralPage r a n :=
  (C.nextPageEquiv r a n).trans (C.vanishingPageCohomologyEquiv r a n hd hi)
end CodexAIGC.MixedHodge.WeightedCochainComplex

namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem pageInductiveFiltration_succ_of_vanishing (r : ℕ) (a n p : ℤ)
    (hd : C.toWeightedCochainComplex.spectralDifferential r a n = 0)
    (hi : C.toWeightedCochainComplex.spectralIncoming r a n = 0) :
    (C.pageInductiveFiltration (r+1) a n).step p =
      ((C.pageInductiveFiltration r a n).step p).comap
        (C.toWeightedCochainComplex.vanishingNextPageEquiv r a n hd hi).toLinearMap := by
  change ((C.pageHomologyFiltration r a n (C.pageInductiveFiltration r a n)).step p).comap
    (C.toWeightedCochainComplex.nextPageEquiv r a n).toLinearMap = _
  have h := GenericZeroPage.cohomologyEquiv_subspace _ _ hd
    (C.toWeightedCochainComplex.pageIncomingToCycles_eq_zero r a n hi)
    ((C.pageInductiveFiltration r a n).step p)
  change (C.pageHomologyFiltration r a n (C.pageInductiveFiltration r a n)).step p =
    ((C.pageInductiveFiltration r a n).step p).comap
      (C.toWeightedCochainComplex.vanishingPageCohomologyEquiv r a n hd hi).toLinearMap at h
  rw [h,← Submodule.comap_comp]
  rfl
end CodexAIGC.MixedHodge.BifilteredCochainComplex
