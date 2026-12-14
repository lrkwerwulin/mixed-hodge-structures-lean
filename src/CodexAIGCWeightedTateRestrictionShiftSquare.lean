import CodexAIGCWeightedGradedRestrictionNaturality
import CodexAIGCWeightedTateGradedComparisonTransport

/-! Prepared, unverified: restriction, weight reindexing, and the true
associated quotient dictionaries commute. The square is proved on actual
numerator quotient classes, not supplied as comparison data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S]

def weightShiftRestrictionIso (f : K →+* S) (C : BoundedWeightedCochain S) (s : ℤ) :
    (restrict f C).weightReindex s ≅ restrict f (C.weightReindex s) :=
  eqToIso rfl

theorem weightShiftRestriction_graded_square (f : K →+* S)
    (C : BoundedWeightedCochain S) (s a : ℤ) :
    (weightReindexGradedBoundedIso (restrict f C) s a).hom ≫
      (restrictedGradedBoundedIso f C (a+s)).hom =
    (gradedFunctor (K:=K) a).map (weightShiftRestrictionIso f C s).hom ≫
      (restrictedGradedBoundedIso f (C.weightReindex s) a).hom ≫
        (restrictBoundedCochain f).map (weightReindexGradedBoundedIso C s a).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := ((((restrict f C).weightReindex s).weighted.weight i).gradedDenominator a).mkQ_surjective x
  change gradedClass ((C.weighted.weight i).step (a+s))
      ((C.weighted.weight i).step (a+s-1)) ⟨v.val,_⟩ =
    gradedClass ((C.weighted.weight i).step (a+s))
      ((C.weighted.weight i).step (a+s-1)) ⟨v.val,_⟩
  rfl

end CodexAIGC.MixedHodge.BoundedWeightedCochain