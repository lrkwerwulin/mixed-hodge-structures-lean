import CodexAIGCSpectralScalarDifferentials
import CodexAIGCSpectralScalarFiltrations
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
def scalarPairComparison (P Q : Submodule ℚ V) (PC QC : Submodule ℂ (Carrier V))
    (hP : PC=P.baseChange ℂ) (hQ : QC=Q.baseChange ℂ) :
    GradedQuotient PC QC ≃ₗ[ℂ] Carrier (GradedQuotient P Q) :=
  (subspacePairCast _ _ _ _ hP hQ).trans (generalAmbientGradedComparison P Q)

theorem scalarPairComparison_natural
    (P Q : Submodule ℚ V) (P' Q' : Submodule ℚ U) (f : V →ₗ[ℚ] U)
    (hP : ∀ x, x ∈ P → f x ∈ P') (hQ : ∀ x, x ∈ Q → f x ∈ Q')
    (PC QC : Submodule ℂ (Carrier V)) (PC' QC' : Submodule ℂ (Carrier U))
    (heP : PC=P.baseChange ℂ) (heQ : QC=Q.baseChange ℂ)
    (heP' : PC'=P'.baseChange ℂ) (heQ' : QC'=Q'.baseChange ℂ)
    (hPC : ∀ x, x ∈ PC → f.baseChange ℂ x ∈ PC')
    (hQC : ∀ x, x ∈ QC → f.baseChange ℂ x ∈ QC') :
    (scalarPairComparison P' Q' PC' QC' heP' heQ').toLinearMap.comp
      (gradedMap PC QC PC' QC' (f.baseChange ℂ) hPC hQC)=
      ((gradedMap P Q P' Q' f hP hQ).baseChange ℂ).comp
        (scalarPairComparison P Q PC QC heP heQ).toLinearMap := by
  subst PC
  subst QC
  subst PC'
  subst QC'
  exact generalAmbientGradedComparison_natural P Q P' Q' f hP hQ hPC hQC
end CodexAIGC.MixedHodge.Complexification
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open Complexification
variable (C : FilteredRationalCochainComplex.{u})

theorem complexifiedPageEquiv_differential (r : ℕ) (a n : ℤ) :
    (C.complexifiedPageEquiv r (a-(r:ℤ)) (n+1)).toLinearMap.comp
      (C.toComplexBifiltered.toWeightedCochainComplex.spectralDifferential r a n)=
      ((C.spectralDifferential r a n).baseChange ℂ).comp
        (C.complexifiedPageEquiv r a n).toLinearMap := by
  exact scalarPairComparison_natural (C.spectralCycles r a n) (C.spectralBoundaries r a n)
    (C.spectralCycles r (a-(r:ℤ)) (n+1)) (C.spectralBoundaries r (a-(r:ℤ)) (n+1))
    (C.complex.d n (n+1)).hom (C.differential_preserves_spectralCycles r a n)
    (C.differential_preserves_spectralBoundaries r a n) _ _ _ _
    (C.complexified_spectralCycles r a n) (C.complexified_spectralBoundaries r a n)
    (C.complexified_spectralCycles r (a-(r:ℤ)) (n+1))
    (C.complexified_spectralBoundaries r (a-(r:ℤ)) (n+1))
    (C.toComplexBifiltered.toWeightedCochainComplex.differential_preserves_spectralCycles r a n)
    (C.toComplexBifiltered.toWeightedCochainComplex.differential_preserves_spectralBoundaries r a n)

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
