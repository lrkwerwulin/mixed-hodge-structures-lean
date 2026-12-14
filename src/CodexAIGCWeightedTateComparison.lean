import CodexAIGCWeightedTateQuasiIso
import CodexAIGCWeightedTatePeriod
import CodexAIGCBoundedWeightedRestriction
import CodexAIGCComparisonAppendRealization
import CodexAIGCComparisonMappedRealization

/-! Prepared, unverified: full raw kappa diagrams for basis-normalized
Tate reindexing, with the literal period appended as an actual final arrow. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℂ]
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}

theorem weightReindex_restrict (D : BoundedWeightedCochain ℂ) (s : ℤ) :
    (restrict (algebraMap K ℂ) D).weightReindex s =
      restrict (algebraMap K ℂ) (D.weightReindex s) := rfl

def tateReindexTargetIso (D : BoundedWeightedCochain ℂ) (k : ℤ) :
    (restrict (algebraMap K ℂ) D).weightReindex (2*k) ≅
      restrict (algebraMap K ℂ) (D.weightReindex (2*k)) :=
  eqToIso (weightReindex_restrict D (2*k))

def tatePeriodArrow (D : BoundedWeightedCochain ℂ) (k : ℤ) :
    restrict (algebraMap K ℂ) (D.weightReindex (2*k)) ⟶
      restrict (algebraMap K ℂ) (D.weightReindex (2*k)) :=
  (restrictFunctor (algebraMap K ℂ)).map (periodIso (D.weightReindex (2*k)) k).hom

instance tatePeriodArrow_isIso (D : BoundedWeightedCochain ℂ) (k : ℤ) :
    IsIso (tatePeriodArrow (K:=K) D k) := by unfold tatePeriodArrow; infer_instance

def tateComparison
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (k : ℤ) : PseudoMorphism (filteredQuasiIso (K:=K)) (C.weightReindex (2*k))
      (restrict (algebraMap K ℂ) (D.weightReindex (2*k))) :=
  ((b.map (weightReindexFunctor (2*k))
    (fun f hf => weightReindex_filteredQuasiIso f hf (2*k))).postcompose
      (tateReindexTargetIso (K:=K) D k).hom
      (filteredQuasiIso_of_isIso _)).postcompose (tatePeriodArrow (K:=K) D k)
        (filteredQuasiIso_of_isIso _)

variable {E : Type*} [Category E]
theorem tateComparison_realize
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (k : ℤ) (F : BoundedWeightedCochain K ⥤ E)
    (hF : (filteredQuasiIso (K:=K)).IsInvertedBy F) :
    (tateComparison b k).realize F hF =
      (b.map (weightReindexFunctor (2*k))
        (fun f hf => weightReindex_filteredQuasiIso f hf (2*k))).realize F hF ≫
      F.map (tateReindexTargetIso (K:=K) D k).hom ≫ F.map (tatePeriodArrow (K:=K) D k) := by
  unfold tateComparison
  rw [PseudoMorphism.realize_postcompose_arrow,PseudoMorphism.realize_postcompose_arrow]
  exact Category.assoc _ _ _

end CodexAIGC.MixedHodge.BoundedWeightedCochain