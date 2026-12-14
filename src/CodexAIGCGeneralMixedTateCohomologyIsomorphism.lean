import CodexAIGCGeneralMixedTateCohomologyMorphism

/-! Prepared: the actual Tate cohomology carrier equivalence has a genuine
MHS inverse, derived from strictness on retained original coefficient modules. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

def literalTateCohomologyInverse (H : GeneralCoefficientMixedHodgeComplex R) (k n : ℤ) :
    letI := H.cohomology_finite n
    letI := (H.literalTate k).cohomology_finite n
    RationalizedCoefficientMixedHodgeMorphism
      (CanonicalMixedTate.literalTate R k (H.source.complex.homology n) (H.cohomologyMixed n))
      ((H.literalTate k).cohomologyMixed n) := by
  letI := H.cohomology_finite n
  letI := (H.literalTate k).cohomology_finite n
  exact (H.literalTateCohomologyMorphism k n).inverse
    (H.literalTateCohomologyTensorEquiv k n).bijective

theorem literalTateCohomology_inverse_comp (H : GeneralCoefficientMixedHodgeComplex R)
    (k n : ℤ) :
    letI := H.cohomology_finite n
    letI := (H.literalTate k).cohomology_finite n
    RationalizedCoefficientMixedHodgeMorphism.comp (H.literalTateCohomologyInverse k n)
      (H.literalTateCohomologyMorphism k n) =
      RationalizedCoefficientMixedHodgeMorphism.id ((H.literalTate k).cohomologyMixed n) := by
  letI := H.cohomology_finite n
  letI := (H.literalTate k).cohomology_finite n
  exact RationalizedCoefficientMixedHodgeMorphism.inverse_comp
    (H.literalTateCohomologyMorphism k n) (H.literalTateCohomologyTensorEquiv k n).bijective

theorem literalTateCohomology_comp_inverse (H : GeneralCoefficientMixedHodgeComplex R)
    (k n : ℤ) :
    letI := H.cohomology_finite n
    letI := (H.literalTate k).cohomology_finite n
    RationalizedCoefficientMixedHodgeMorphism.comp (H.literalTateCohomologyMorphism k n)
      (H.literalTateCohomologyInverse k n) =
      RationalizedCoefficientMixedHodgeMorphism.id
        (CanonicalMixedTate.literalTate R k (H.source.complex.homology n) (H.cohomologyMixed n)) := by
  letI := H.cohomology_finite n
  letI := (H.literalTate k).cohomology_finite n
  exact RationalizedCoefficientMixedHodgeMorphism.comp_inverse
    (H.literalTateCohomologyMorphism k n) (H.literalTateCohomologyTensorEquiv k n).bijective

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex