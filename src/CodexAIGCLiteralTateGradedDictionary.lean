import CodexAIGCLiteralTateWeightedComparison
import CodexAIGCNativeTateReindex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Prepared, unverified: genuine associated-graded chain and cohomology
basis dictionaries for the literal rational Tate tensor. Finiteness is
transported on cohomology alone; no finite-dimensional term is needed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalTateTensor
open CategoryTheory
variable {K : Type} [Field K] [Algebra ℚ K]

def gradedBasisIso (C : BoundedWeightedCochain K) (k a : ℤ) :
    (bounded C k).weighted.weightGraded a ≅ C.weighted.weightGraded (a+2*k) :=
  ((BoundedWeightedCochain.gradedFunctor a ⋙
    Comparison.BoundedCochain.forget (ModuleCat K)).mapIso (boundedBasisIso C k)).trans
      (C.weighted.weightReindexGradedIso (2*k) a)

def gradedCohomologyBasisIso (C : BoundedWeightedCochain K) (k a n : ℤ) :
    ((bounded C k).weighted.weightGraded a).homology n ≅
      (C.weighted.weightGraded (a+2*k)).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℤ) n).mapIso
    (gradedBasisIso C k a)

theorem graded_cohomology_finite (C : BoundedWeightedCochain K) (k a n : ℤ)
    [Module.Finite K ((C.weighted.weightGraded (a+2*k)).homology n)] :
    Module.Finite K (((bounded C k).weighted.weightGraded a).homology n) :=
  Module.Finite.equiv (gradedCohomologyBasisIso C k a n).toLinearEquiv.symm

end CodexAIGC.MixedHodge.RationalTateTensor