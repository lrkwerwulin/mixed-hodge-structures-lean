import CodexAIGCKoszulWeightFactor
import CodexAIGCPetersSteenbrinkCh04GeneralFilteredComplexes

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulWeightFactor

open NativeModuleSheaves NativeSheafCoefficients
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Rational comparison maps factor through the coefficient restriction of the original
logarithmic weight step in the same bounded degrees. -/
theorem exists_restricted_factor (p : ℕ)
    (f : koszulComplex D p ⟶ (restrictComplex X.space (algebraMap ℚ ℂ)).obj (logarithmicDeRham D)) :
    ∃! u : koszulComplex D p ⟶ (restrictComplex X.space (algebraMap ℚ ℂ)).obj
        ((logWeight D).step p : NativeSheafFilteredComplexData.Complex ℂ X.space),
      u ≫ (restrictComplex X.space (algebraMap ℚ ℂ)).map ((logWeight D).step p).arrow = f := by
  apply CochainFactorization.exists_factor
  intro i
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with n hn
    subst i
    by_cases hp : n ≤ p
    · right
      let a := ((logWeight D).step p).arrow.f (n : ℤ)
      haveI : IsIso a := term_full D p n hp
      exact inferInstanceAs (IsIso ((restrict X.space (algebraMap ℚ ℂ)).map a))
    · left
      exact ((koszulModel D p).above n (by omega)).of_iso
        ((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl)
  · left
    letI : (koszulComplex D p).IsStrictlyGE 0 :=
      inferInstanceAs (CochainComplex.IsStrictlyGE
        ((koszulModel D p).complex.extend ComplexShape.embeddingUpNat) 0)
    exact (koszulComplex D p).isZero_of_isStrictlyGE 0 i (by omega)

end CodexAIGC.KoszulWeightFactor

#print axioms CodexAIGC.KoszulWeightFactor.exists_restricted_factor