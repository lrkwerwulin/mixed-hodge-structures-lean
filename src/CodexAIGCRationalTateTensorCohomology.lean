import CodexAIGCRationalTateTensorFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Prepared, unverified: actual rational Tate tensor/cohomology comparison.
The proof uses a genuine whole-chain basis isomorphism, without finite terms. -/
noncomputable section
namespace CodexAIGC.MixedHodge.RationalTateTensor
open CategoryTheory
variable (R : Type) [Field R] [Algebra ℚ R] (k : ℤ)

def cohomologyBasisIso (C : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    (complex R k C).homology n ≅ C.homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).mapIso
    (basisChainIso R k C)

def cohomologyTensorEquiv (C : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    (complex R k C).homology n ≃ₗ[R]
      (moduleFunctor R k).obj (C.homology n) :=
  (cohomologyBasisIso R k C n).toLinearEquiv.trans (basisEquiv R k (C.homology n)).symm

theorem cohomologyTensorEquiv_basis (C : CochainComplex (ModuleCat R) ℤ) (n : ℤ)
    (x : (complex R k C).homology n) :
    basisEquiv R k (C.homology n) (cohomologyTensorEquiv R k C n x) =
      (cohomologyBasisIso R k C n).hom x := by
  exact (basisEquiv R k (C.homology n)).apply_symm_apply _

end CodexAIGC.MixedHodge.RationalTateTensor