import CodexAIGCGeneralMixedCohomologyFunctor

/-! Prepared: forgetting the genuine MHS cohomology functor recovers the
actual original R-module cohomology functor, with no replacement carrier. -/
noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]

theorem cohomologyMixedFunctor_forget (n : ℤ) :
    cohomologyMixedFunctor R n ⋙ RationalizedMixedHodgeCat.forget R
      (CanonicalRationalization.Carrier R) (CanonicalRationalization.identification R) =
    sourceFunctor R ⋙ BoundedCochain.cohomologyFunctor (ModuleCat R) n := by
  rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex