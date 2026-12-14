import CodexAIGCGeneralMixedLiteralTateFactory
import CodexAIGCIntegerTateTensorCohomology

/-! Prepared, unverified: actual original-R Hn tensor carrier, preserving
all torsion. This is a linear carrier dictionary; its MHS compatibility is
proved separately and is not asserted by this definition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

def literalTateCohomologyTensorEquiv (H : GeneralCoefficientMixedHodgeComplex R)
    (k n : ℤ) :
    ((H.literalTate k).source.complex.homology n) ≃ₗ[R]
      (IntegerTateTensor.moduleFunctor R k).obj (H.source.complex.homology n) :=
  IntegerTateTensor.cohomologyTensorEquiv R k H.source.complex n

theorem literalTateCohomologyTensorEquiv_basis (H : GeneralCoefficientMixedHodgeComplex R)
    (k n : ℤ) (x : (H.literalTate k).source.complex.homology n) :
    IntegerTateTensor.basisEquiv R k (H.source.complex.homology n)
      (H.literalTateCohomologyTensorEquiv k n x) =
    (IntegerTateTensor.cohomologyBasisIso R k H.source.complex n).hom x :=
  IntegerTateTensor.cohomologyTensorEquiv_basis R k H.source.complex n x

theorem literalTate_native_weight_step (H : GeneralCoefficientMixedHodgeComplex R)
    (k i a : ℤ) :
    (((H.literalTate k).native.bifiltered.weight i).step a) =
      ((H.native.bifiltered.weight i).step (a+2*k)) := rfl

theorem literalTate_native_hodge_step (H : GeneralCoefficientMixedHodgeComplex R)
    (k i p : ℤ) :
    (((H.literalTate k).native.bifiltered.filtration i).step p) =
      ((H.native.bifiltered.filtration i).step (p+k)) := rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
