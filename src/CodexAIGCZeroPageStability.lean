import CodexAIGCRationalHodgeE2

/-! Canonical page stabilization when actual outgoing and incoming
differentials vanish, including transport of the inductive Hodge filtration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open Complexification

def zeroDifferentialKernelEquiv {V U : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup U] [Module ℚ U] (d : V →ₗ[ℚ] U) (hd : d=0) :
    LinearMap.ker d ≃ₗ[ℚ] V :=
  LinearEquiv.ofBijective (LinearMap.ker d).subtype (by
    constructor
    · exact Subtype.val_injective
    · intro x
      exact ⟨⟨x,by rw [hd]; rfl⟩,rfl⟩)

def zeroDifferentialCohomologyEquiv {A V U : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup U] [Module ℚ U] (d : V →ₗ[ℚ] U) (f : A →ₗ[ℚ] LinearMap.ker d)
    (hd : d=0) (hf : f=0) :
    (LinearMap.ker d ⧸ LinearMap.range f) ≃ₗ[ℚ] V :=
  ((LinearMap.range f).quotEquivOfEqBot (by rw [hf,LinearMap.range_zero])).trans
    (zeroDifferentialKernelEquiv d hd)

theorem zeroDifferentialCohomologyEquiv_projection {A V U : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup U] [Module ℚ U] (d : V →ₗ[ℚ] U) (f : A →ₗ[ℚ] LinearMap.ker d)
    (hd : d=0) (hf : f=0) :
    (zeroDifferentialCohomologyEquiv d f hd hf).toLinearMap.comp (LinearMap.range f).mkQ=
      (LinearMap.ker d).subtype := by
  apply LinearMap.ext
  intro x
  simp [zeroDifferentialCohomologyEquiv,zeroDifferentialKernelEquiv]

theorem zeroDifferentialCohomologyFiltration {A V U : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup U] [Module ℚ U] (d : V →ₗ[ℚ] U) (f : A →ₗ[ℚ] LinearMap.ker d)
    (hd : d=0) (hf : f=0) (F : Submodule ℂ (Carrier V)) :
    (F.comap ((LinearMap.ker d).subtype.baseChange ℂ)).map
      ((LinearMap.range f).mkQ.baseChange ℂ)=
    F.comap ((zeroDifferentialCohomologyEquiv d f hd hf).toLinearMap.baseChange ℂ) := by
  have he := congrArg (fun l => l.baseChange ℂ)
    (zeroDifferentialCohomologyEquiv_projection d f hd hf)
  rw [LinearMap.baseChange_comp] at he
  rw [← he,Submodule.comap_comp]
  exact Submodule.map_comap_eq_of_surjective
    (LinearMap.baseChange_surjective ℂ (LinearMap.range f).mkQ_surjective) _

namespace FilteredRationalCochainComplex
variable (C : FilteredRationalCochainComplex.{u})

theorem pageIncomingToCycles_eq_zero_of_incoming_zero (r : ℕ) (a n : ℤ)
    (hi : C.spectralIncoming r a n=0) : C.pageIncomingToCycles r a n=0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change C.spectralIncoming r a n x=0
  rw [hi,LinearMap.zero_apply]

def zeroPageCohomologyEquiv (r : ℕ) (a n : ℤ)
    (hd : C.spectralDifferential r a n=0) (hi : C.spectralIncoming r a n=0) :
    C.PageCohomology r a n ≃ₗ[ℚ] C.SpectralPage r a n :=
  zeroDifferentialCohomologyEquiv (C.spectralDifferential r a n) (C.pageIncomingToCycles r a n)
    hd (C.pageIncomingToCycles_eq_zero_of_incoming_zero r a n hi)

def zeroNextPageEquiv (r : ℕ) (a n : ℤ)
    (hd : C.spectralDifferential r a n=0) (hi : C.spectralIncoming r a n=0) :
    C.SpectralPage (r+1) a n ≃ₗ[ℚ] C.SpectralPage r a n :=
  (C.nextPageEquiv r a n).trans (C.zeroPageCohomologyEquiv r a n hd hi)

theorem pageHomologyHodge_of_zero (r : ℕ) (a n p : ℤ)
    (hd : C.spectralDifferential r a n=0) (hi : C.spectralIncoming r a n=0)
    (F : DecreasingFiltration ℂ (Carrier (C.SpectralPage r a n))) :
    (C.pageHomologyHodge r a n F).step p=
      (F.step p).comap ((C.zeroPageCohomologyEquiv r a n hd hi).toLinearMap.baseChange ℂ) :=
  zeroDifferentialCohomologyFiltration _ _ hd
    (C.pageIncomingToCycles_eq_zero_of_incoming_zero r a n hi) (F.step p)

theorem pageInductiveHodge_succ_of_zero (r : ℕ) (a n p : ℤ)
    (hd : C.spectralDifferential r a n=0) (hi : C.spectralIncoming r a n=0) :
    (C.pageInductiveHodge (r+1) a n).step p=
      ((C.pageInductiveHodge r a n).step p).comap
        ((C.zeroNextPageEquiv r a n hd hi).toLinearMap.baseChange ℂ) := by
  change ((C.pageHomologyHodge r a n (C.pageInductiveHodge r a n)).step p).comap
    ((C.nextPageEquiv r a n).toLinearMap.baseChange ℂ)=_
  rw [C.pageHomologyHodge_of_zero r a n p hd hi,← Submodule.comap_comp,← LinearMap.baseChange_comp]
  rfl

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge
