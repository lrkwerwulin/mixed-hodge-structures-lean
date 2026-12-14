import CodexAIGCGeneralMixedPurePageRecursion
import CodexAIGCGeneralMixedHigherScalarDifferentials
import CodexAIGCFieldCoefficientWeightVanishing
import CodexAIGCSubmodulePreservationEquivalence
import CodexAIGCGenericSpectralDirectMorphisms

/-! An intermediate proposition recording an actual derived pure-page
presentation. It is not a field or hypothesis of the MHC definition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def HasPurePagePresentation (t : ℕ) : Prop := ∀ a n : ℤ,
  ∃ hfinite : Module.Finite (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage (t+1) a n),
    letI := hfinite
    ∃ A : CoefficientHodgeStructure (CanonicalRationalization.Carrier R)
        (H.rationalized.weighted.SpectralPage (t+1) a n),
      A.IsWeight (a+n) ∧ ∀ p : ℤ,
        (A.hodge.step p).map (H.positivePageScalarEquiv t a n).toLinearMap =
          (H.native.bifiltered.pageInductiveFiltration (t+1) a n).step p

theorem higherPage_zero_of_pure_presentation (t : ℕ) (ht : 1 ≤ t)
    (hp : H.HasPurePagePresentation t)
    (hcomp : ∀ a n p : ℤ,
      (H.native.bifiltered.pageDirectFiltration (t+1) a n).step p =
        (H.native.bifiltered.pageInductiveFiltration (t+1) a n).step p)
    (a n : ℤ) : H.rationalized.weighted.spectralDifferential (t+1) a n = 0 ∧
      H.rationalized.weighted.spectralIncoming (t+1) a n = 0 := by
  obtain ⟨hfiniteA,A,hA,hFA⟩ := hp a n
  letI := hfiniteA
  obtain ⟨hfiniteB,B,hB,hFB⟩ := hp (a-((t+1:ℕ):ℤ)) (n+1)
  letI := hfiniteB
  obtain ⟨hfiniteP,P,hP,hFP⟩ := hp (a+((t+1:ℕ):ℤ)) (n-1)
  letI := hfiniteP
  constructor
  · apply fieldCoefficientHigherWeight_preserving_map_eq_zero A B hA hB
      (H.rationalized.weighted.spectralDifferential (t+1) a n) _ (by omega)
    intro p
    have hpres := H.native.bifiltered.spectralDifferential_direct_filtration_preserves
      (t+1) a n p
    rw [hcomp a n p,hcomp (a-((t+1:ℕ):ℤ)) (n+1) p] at hpres
    exact submodule_preserves_of_equiv_square
      ((H.rationalized.weighted.spectralDifferential (t+1) a n).baseChange ℂ)
      (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential (t+1) a n)
      (H.positivePageScalarEquiv t a n)
      (H.positivePageScalarEquiv t (a-((t+1:ℕ):ℤ)) (n+1))
      (A.hodge.step p) (B.hodge.step p)
      ((H.native.bifiltered.pageInductiveFiltration (t+1) a n).step p)
      ((H.native.bifiltered.pageInductiveFiltration (t+1) (a-((t+1:ℕ):ℤ)) (n+1)).step p)
      (hFA p) (hFB p) (H.positivePageScalarEquiv_differential t a n) hpres
  · apply fieldCoefficientHigherWeight_preserving_map_eq_zero P A hP hA
      (H.rationalized.weighted.spectralIncoming (t+1) a n) _ (by omega)
    intro p
    have hpres := H.native.bifiltered.spectralIncoming_direct_filtration_preserves
      (t+1) a n p
    rw [hcomp (a+((t+1:ℕ):ℤ)) (n-1) p,hcomp a n p] at hpres
    exact submodule_preserves_of_equiv_square
      ((H.rationalized.weighted.spectralIncoming (t+1) a n).baseChange ℂ)
      (H.native.bifiltered.toWeightedCochainComplex.spectralIncoming (t+1) a n)
      (H.positivePageScalarEquiv t (a+((t+1:ℕ):ℤ)) (n-1))
      (H.positivePageScalarEquiv t a n)
      (P.hodge.step p) (A.hodge.step p)
      ((H.native.bifiltered.pageInductiveFiltration (t+1) (a+((t+1:ℕ):ℤ)) (n-1)).step p)
      ((H.native.bifiltered.pageInductiveFiltration (t+1) a n).step p)
      (hFP p) (hFA p) (H.positivePageScalarEquiv_incoming t a n) hpres

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
