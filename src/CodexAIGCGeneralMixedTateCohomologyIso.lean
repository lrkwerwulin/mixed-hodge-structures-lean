import CodexAIGCGeneralMixedTateCohomologyIsomorphism
import CodexAIGCGeneralMixedCohomologyFunctor

/-! Prepared: categorical version of the actual retained-coefficient Tate
cohomology isomorphism, with the independent tensor module as its target. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

def literalTateCohomologyTarget (H : GeneralCoefficientMixedHodgeComplex R) (k n : ℤ) :
    RationalizedMixedHodgeCat R (CanonicalRationalization.Carrier R)
      (CanonicalRationalization.identification R) := by
  letI := H.cohomology_finite n
  exact {
    carrier := CanonicalMixedTate.Carrier R k (H.source.complex.homology n)
    finite := inferInstance
    hodge := CanonicalMixedTate.literalTate R k (H.source.complex.homology n) (H.cohomologyMixed n) }

def literalTateCohomologyIso (H : GeneralCoefficientMixedHodgeComplex R) (k n : ℤ) :
    cohomologyMixedObject R (H.literalTate k) n ≅ H.literalTateCohomologyTarget k n := by
  letI := H.cohomology_finite n
  letI := (H.literalTate k).cohomology_finite n
  exact {
    hom := H.literalTateCohomologyMorphism k n
    inv := H.literalTateCohomologyInverse k n
    hom_inv_id := H.literalTateCohomology_inverse_comp k n
    inv_hom_id := H.literalTateCohomology_comp_inverse k n }

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex