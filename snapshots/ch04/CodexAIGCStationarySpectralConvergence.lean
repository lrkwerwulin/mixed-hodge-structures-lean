import CodexAIGCFiltrationSpectralStability
import CodexAIGCGenericSpectralConvergence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.StationarySpectralConvergence
open MixedHodge
variable {K : Type} [Field K] (C : WeightedCochainComplex K)

def ZeroDifferentials : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ a n : ℤ, C.spectralDifferential r a n = 0

variable {C}
theorem incoming_zero (h : ZeroDifferentials C) (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    C.spectralIncoming r a n = 0 := by
  rw [C.spectralIncoming_eq_differentialTo]
  unfold WeightedCochainComplex.spectralDifferentialTo
  rw [h r hr _ _]
  simp only [LinearMap.comp_zero]

def pageToOne (h : ZeroDifferentials C) :
    (m : ℕ) → (a n : ℤ) → C.SpectralPage (m+1) a n ≃ₗ[K] C.SpectralPage 1 a n
  | 0,a,n => LinearEquiv.refl K _
  | m+1,a,n =>
    (C.zeroNextPageEquiv (m+1) a n (h (m+1) (by omega) a n)
      (incoming_zero h (m+1) (by omega) a n)).trans (pageToOne h m a n)

def oneToGraded (h : ZeroDifferentials C) (a n : ℤ) :
    C.SpectralPage 1 a n ≃ₗ[K] (C.cohomologyWeight n).Graded a := by
  let R := Classical.choose (C.eventually_stable a n)
  have hR := Classical.choose_spec (C.eventually_stable a n)
  have hZB := hR (R+1) (by omega)
  exact (pageToOne h R a n).symm.trans (C.pageGradedHomologyEquiv (R+1) a n hZB.1 hZB.2)

theorem differentialTo_zero_iff (r : ℕ) (a n b m : ℤ)
    (hab : a-(r : ℤ)=b) (hnm : n+1=m) :
    C.spectralDifferentialTo r a n b m hab hnm = 0 ↔ C.spectralDifferential r a n = 0 := by
  subst b
  subst m
  rfl

end CodexAIGC.StationarySpectralConvergence
