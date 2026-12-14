import CodexAIGCGodementStepProjection
import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCNativeGodementHypercohomologyComputation
import CodexAIGCNativeSheafWeightedComparisonGrading

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.GodementStepCohomology
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.PetersSteenbrink.Ch04
variable {K : Type} [Field K] {X : TopCat}

def plus (C : BoundedFiltered K X) : CochainComplex.Plus (ModuleSheaf K X) :=
  ⟨C.complex,C.boundedBelow⟩

def step (C : BoundedFiltered K X) (a : ℤ) := subcomplexPlus (plus C) (C.weight.step a)

def inclusion (C : BoundedFiltered K X) (a : ℤ) : step C a ⟶ plus C :=
  ObjectProperty.homMk (C.weight.step a).arrow

def toGrade (C : BoundedFiltered K X) (a : ℤ) : step C a ⟶ weightedGradedPlus C a :=
  ObjectProperty.homMk (C.weight.gradedProjection a)

def iso (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] (a n : ℤ) :
    (hypercohomologyComparisonFunctor X K n).obj (step C a) ≅
      ((C.godementSectionsWeightedWithBound N).weighted.weightSubcomplex a).homology n :=
  nativeGodementHypercohomologyComputedIso K X (step C a) n ≪≫
    (homologyFunctor (ModuleCat K) (.up ℤ) n).mapIso (GodementStepProjection.stepIso C N a)

theorem inclusion_square (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] (a n : ℤ) :
    (hypercohomologyComparisonFunctor X K n).map (inclusion C a) ≫
      (nativeGodementHypercohomologyComputedIso K X (plus C) n).hom =
    (iso C N a n).hom ≫
      homologyMap (((C.godementSectionsWeightedWithBound N).weighted.weightInclusion a).chainMap) n := by
  have hn := nativeGodementHypercohomologyComputedIso_naturality K X (inclusion C a) n
  have hi := congrArg (fun m => homologyMap m n) (GodementStepProjection.stepIso_inclusion C N a)
  simp only [homologyMap_comp] at hi
  calc
   _ = (nativeGodementHypercohomologyComputedIso K X (step C a) n).hom ≫
       homologyMap ((nativeGodementSectionsComplexFunctor K X).map (C.weight.step a).arrow) n := hn
   _ = _ := by
     dsimp only [iso,Iso.trans_hom,Functor.mapIso_hom]
     exact (congrArg (fun m => (nativeGodementHypercohomologyComputedIso K X (step C a) n).hom ≫ m) hi.symm).trans
       (Category.assoc _ _ _).symm

theorem projection_square (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] (a n : ℤ) :
    (hypercohomologyComparisonFunctor X K n).map (toGrade C a) ≫
      (nativeGodementHypercohomologyComputedIso K X (weightedGradedPlus C a) n).hom =
    (iso C N a n).hom ≫
      homologyMap (SpectralEOneCycleDictionary.projection (C.godementSectionsWeightedWithBound N).weighted a) n ≫
      homologyMap (C.godementSectionsWeightGradedIso N a).hom n := by
  have hn := nativeGodementHypercohomologyComputedIso_naturality K X (toGrade C a) n
  have hp := congrArg (fun m => homologyMap m n) (GodementStepProjection.stepIso_projection C N a)
  simp only [homologyMap_comp] at hp
  calc
   _ = (nativeGodementHypercohomologyComputedIso K X (step C a) n).hom ≫
       homologyMap ((nativeGodementSectionsComplexFunctor K X).map (C.weight.gradedProjection a)) n := hn
   _ = _ := by
     dsimp only [iso,Iso.trans_hom,Functor.mapIso_hom]
     exact (congrArg (fun m => (nativeGodementHypercohomologyComputedIso K X (step C a) n).hom ≫ m) hp.symm).trans
       (Category.assoc _ _ _).symm

end CodexAIGC.GodementStepCohomology
