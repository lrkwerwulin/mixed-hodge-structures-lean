import CodexAIGCLiteralTateGradedDictionary
import CodexAIGCWeightedTateGradedComparisonTransport

/-! Prepared, unverified: literal rational Tate tensor followed by actual
GrW is naturally isomorphic to the original weight-(a+2k) graded functor. -/
noncomputable section
namespace CodexAIGC.MixedHodge.RationalTateTensor
open CategoryTheory
variable {K : Type} [Field K] [Algebra ℚ K]

def gradedBasisNatIso (k a : ℤ) :
    weightedFunctor (K:=K) k ⋙ BoundedWeightedCochain.gradedFunctor a ≅
      BoundedWeightedCochain.gradedFunctor (a+2*k) :=
  (Functor.isoWhiskerRight (weightedBasisNatIso (K:=K) k)
    (BoundedWeightedCochain.gradedFunctor a)).trans
      (BoundedWeightedCochain.weightReindexGradedNatIso (2*k) a)

end CodexAIGC.MixedHodge.RationalTateTensor