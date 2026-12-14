import CodexAIGCRationalWeightedTateTensor
import CodexAIGCIntegerTateComparisonFunctor
import CodexAIGCSourceLinearCoefficientComparisons
import CodexAIGCComparisonAppendRealization
import CodexAIGCComparisonMappedRealization

/-! Prepared, unverified: the literal integer Tate tensor of the original
coefficient complex and the literal rational Tate tensor of the field complex
are connected by actual basis maps. The entire first comparison diagram is
mapped, including all intermediate vertices and quasi-isomorphism tails. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {R K : Type} [CommRing R] [Field K] [Algebra ℚ K] [Algebra R K]

/-- Actual endpoint dictionary, retaining both literal Tate lattice carriers. -/
def tateFirstTargetIso (C : BoundedWeightedCochain K) (k : ℤ) :
    IntegerTateTensor.bounded R k
      ((restrictBoundedCochain (algebraMap R K)).obj
        (BoundedWeightedCochain.forget.obj C)) ≅
    (restrictBoundedCochain (algebraMap R K)).obj
      (BoundedWeightedCochain.forget.obj (RationalTateTensor.bounded C k)) :=
  (IntegerTateTensor.boundedBasisIso R k _).trans
    ((restrictBoundedCochain (algebraMap R K)).mapIso
      (BoundedWeightedCochain.forget.mapIso
        (RationalTateTensor.boundedBasisIso C k))).symm

/-- All raw kappa data is retained; the true endpoint isomorphism is appended. -/
def tateFirstComparison {X : BoundedCochain (ModuleCat R)}
    {C : BoundedWeightedCochain K}
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap R K) X
      (BoundedWeightedCochain.forget.obj C)) (k : ℤ) :
    SourceLinearCoefficientPseudoMorphism (algebraMap R K)
      (IntegerTateTensor.bounded R k X)
      (BoundedWeightedCochain.forget.obj (RationalTateTensor.bounded C k)) :=
  (a.map (IntegerTateTensor.boundedFunctor R k)
    (fun f hf => IntegerTateTensor.boundedFunctor_quasiIso R k f hf)).postcompose
      (tateFirstTargetIso (R:=R) C k).hom (by
        change QuasiIso
          ((BoundedCochain.forget (ModuleCat R)).map
            (tateFirstTargetIso (R:=R) C k).hom)
        infer_instance)

end CodexAIGC.MixedHodge.Comparison