import CodexAIGCRationalWeightedTateFunctor
import CodexAIGCWeightedTateComparison

/-! Prepared, unverified: the literal Q Tate lattice tensor is applied to
all raw beta vertices. Actual basis dictionaries and the literal period are
then appended at the native complex endpoint. No counit is called an iso. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}

def literalTateTargetIso (D : BoundedWeightedCochain ℂ) (k : ℤ) :
    RationalTateTensor.bounded (restrict (algebraMap K ℂ) D) k ≅
      restrict (algebraMap K ℂ) (D.weightReindex (2*k)) :=
  (RationalTateTensor.boundedBasisIso (restrict (algebraMap K ℂ) D) k).trans
    (tateReindexTargetIso (K:=K) D k)

def literalTateComparison
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (k : ℤ) : PseudoMorphism (filteredQuasiIso (K:=K))
      (RationalTateTensor.bounded C k)
      (restrict (algebraMap K ℂ) (D.weightReindex (2*k))) :=
  ((b.map (RationalTateTensor.weightedFunctor k)
    (fun f hf => RationalTateTensor.weightedFunctor_filteredQuasiIso f hf k)).postcompose
      (literalTateTargetIso (K:=K) D k).hom
      (filteredQuasiIso_of_isIso _)).postcompose (tatePeriodArrow (K:=K) D k)
        (filteredQuasiIso_of_isIso _)

variable {E : Type*} [Category E]
theorem literalTateComparison_realize
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (k : ℤ) (F : BoundedWeightedCochain K ⥤ E)
    (hF : (filteredQuasiIso (K:=K)).IsInvertedBy F) :
    (literalTateComparison b k).realize F hF =
      (b.map (RationalTateTensor.weightedFunctor k)
        (fun f hf => RationalTateTensor.weightedFunctor_filteredQuasiIso f hf k)).realize F hF ≫
      F.map (literalTateTargetIso (K:=K) D k).hom ≫ F.map (tatePeriodArrow (K:=K) D k) := by
  unfold literalTateComparison
  rw [PseudoMorphism.realize_postcompose_arrow,PseudoMorphism.realize_postcompose_arrow]
  exact Category.assoc _ _ _

end CodexAIGC.MixedHodge.BoundedWeightedCochain