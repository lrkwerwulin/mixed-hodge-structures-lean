import CodexAIGCGenericCohomologyWeightGradedFunctor
import CodexAIGCGenericStableRestrictionSquare

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K S : Type} [Field K] [Field S]

def restrictedCohomologyWeightGradedHom (f : K →+* S)
    (D : BoundedWeightedCochain S) (a n : ℤ) :
    ModuleCat.of K (((restrict f D).weighted.cohomologyWeight n).Graded a) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S ((D.weighted.cohomologyWeight n).Graded a)) :=
  ((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.inv ≫
    restrictedStablePageHom f D a n ≫
      (ModuleCat.restrictScalars f).map (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom

theorem restrictedStableCohomology_square (f : K →+* S)
    (D : BoundedWeightedCochain S) (a n : ℤ) :
    ((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom ≫
      restrictedCohomologyWeightGradedHom f D a n =
    restrictedStablePageHom f D a n ≫
      (ModuleCat.restrictScalars f).map (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom := by
  change ((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom ≫
    (((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.inv ≫ _) = _
  rw [Iso.hom_inv_id_assoc]

end CodexAIGC.MixedHodge.BoundedWeightedCochain