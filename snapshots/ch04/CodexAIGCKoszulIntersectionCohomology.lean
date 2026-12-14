import CodexAIGCKoszulSheafCohomology
import CodexAIGCKoszulRankOneSheaf
import CodexAIGCKoszulIntersectionExteriorSheaf

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory

namespace CodexAIGC.KoszulIntersectionCohomology

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open KoszulCohomologyNaturality KoszulIntersectionPresheaf

variable {X : AnalyticManifold}

set_option maxHeartbeats 950000 in
/-- The homology of the chapter's actual complex is the rational constant
sheaf on the labeled analytic multiple intersections, pushed to X. -/
theorem formula (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : q ≤ p) :
    Nonempty (
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
        (koszulComplex D p)) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D q).map).obj
        (constantSheaf ℚ (multipleIntersectionModel D q).analytic.space)) := by
  let J := Opens.grothendieckTopology X.space
  let F := presheafToSheaf J (ModuleCat ℚ)
  let H := sheafToPresheaf J (ModuleCat ℚ)
  obtain ⟨k⟩ := exponentialRational_kernel D
  obtain ⟨c⟩ := exponentialRational_cokernel D
  let k' := H.mapIso k
  let c' := H.mapIso (c ≪≫ modelSheafIso D 1)
  let a := p-q
  let e : presheafTerm (kernel (exponentialRationalSheaf D)).obj
        (cokernel (exponentialRationalSheaf D)).obj a q ≅
        presheafTerm (constantSheaf ℚ X.space).obj (sectionsSheaf D 1).obj a q := by
    refine NatIso.ofComponents (fun U => tensorIso ((SymmetricPowerStalk.power a).mapIso (k'.app U))
      ((ExteriorPowerStalk.power q).mapIso (c'.app U))) ?_
    intro U V j
    exact (presheafTermMap k'.hom c'.hom a q).naturality j
  exact ⟨KoszulSheafCohomology.formula D p q hq ≪≫ F.mapIso e ≪≫
    KoszulRankOne.sheafIso (sectionsSheaf D 1) a q ≪≫ exteriorSheafIso D q ≪≫
    (modelSheafIso D q).symm⟩

#print axioms formula

end CodexAIGC.KoszulIntersectionCohomology

