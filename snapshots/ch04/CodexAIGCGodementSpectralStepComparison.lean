import CodexAIGCGodementSpectralEOne
import CodexAIGCGodementStepCohomology
import CodexAIGCSpectralStepClasses

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.GodementSpectralStepComparison
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.PetersSteenbrink.Ch04
variable {K : Type} [Field K] {X : TopCat}

theorem projection_to_page (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] (a n : ℤ) :
    (hypercohomologyComparisonFunctor X K n).map (GodementStepCohomology.toGrade C a) ≫
      (eOne C N a n).inv =
    (GodementStepCohomology.iso C N a n).hom ≫
      homologyMap (SpectralEOneCycleDictionary.projection (C.godementSectionsWeightedWithBound N).weighted a) n ≫
      ((C.godementSectionsWeightedWithBound N).weighted.eOneComplexHomologyIso a n).inv := by
  apply (cancel_mono (eOne C N a n).hom).mp
  have hp := GodementStepCohomology.projection_square C N a n
  have hq := congrArg (fun m => m ≫
    (nativeGodementHypercohomologyComputedIso K X (weightedGradedPlus C a) n).inv) hp
  calc
   _ = (hypercohomologyComparisonFunctor X K n).map (GodementStepCohomology.toGrade C a) := by
     simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
   _ = (GodementStepCohomology.iso C N a n).hom ≫
       homologyMap (SpectralEOneCycleDictionary.projection (C.godementSectionsWeightedWithBound N).weighted a) n ≫
       homologyMap (C.godementSectionsWeightGradedIso N a).hom n ≫
       (nativeGodementHypercohomologyComputedIso K X (weightedGradedPlus C a) n).inv := by
     simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using hq
   _ = _ := by
     dsimp only [eOne,Iso.trans_hom,Iso.symm_hom,CategoryTheory.Functor.mapIso_hom]
     simp only [Category.assoc,Iso.inv_hom_id_assoc]
     rfl

theorem page_surjective (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N]
    (h : StationarySpectralConvergence.ZeroDifferentials (C.godementSectionsWeightedWithBound N).weighted)
    (a n : ℤ) :
    Function.Surjective (fun x : hypercohomology K X (GodementStepCohomology.step C a) n =>
      (eOne C N a n).inv.hom
        (((hypercohomologyComparisonFunctor X K n).map (GodementStepCohomology.toGrade C a)).hom x)) := by
  intro y
  obtain ⟨z,hz⟩ := SpectralStepClasses.page_surjective (C.godementSectionsWeightedWithBound N).weighted h a n y
  refine ⟨(GodementStepCohomology.iso C N a n).inv z,?_⟩
  have hp := congrArg (fun m => m.hom ((GodementStepCohomology.iso C N a n).inv z))
    (projection_to_page C N a n)
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,Iso.inv_hom_id_apply] at hp
  exact hp.trans hz

end CodexAIGC.GodementSpectralStepComparison
