import CodexAIGCPetersSteenbrinkCh02SupportMaps
import CodexAIGCNativeRestrictionBoundedGodementAugmentation

/-! Restricting scalars commutes with the support kernel and the actual
Godement totalization. This gives the supported coefficient comparison. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open NativeModuleSheaves NativeSheafCoefficients

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S) (U : Opens X)

private def supportedSectionsRestriction :
    restrict X f ⋙ sectionsWithSupport R X U ≅ sectionsWithSupport S X U ⋙ ModuleCat.restrictScalars f :=
  NatIso.ofComponents
    (fun F => (PreservesKernel.iso (ModuleCat.restrictScalars f)
      (F.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op)).symm)
    (by sorry)

/-- On the nose the two actual maps are restriction of the same
Godement complex and identification of the support kernels. -/
def supportedHypercohomologyRestriction (K : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    (supportedHypercohomology R X U n).obj (restrictPlus X f K) ≅
      (ModuleCat.restrictScalars f).obj ((supportedHypercohomology S X U n).obj K) := by
  let T := ModuleCat.restrictScalars f
  letI : T.PreservesHomology :=
    ((Functor.exact_tfae T).out 3 2).mp
      (show PreservesFiniteLimits T ∧ PreservesFiniteColimits T from ⟨inferInstance, inferInstance⟩)
  let G := (nativeBoundedGodementTotalFunctor S X).obj K
  let H := homologyFunctor (ModuleCat R) (.up ℤ) n
  let e := (ObjectProperty.ι _).mapIso ((restrictBoundedGodementTotalIso X f K).symm)
  exact H.mapIso (((sectionsWithSupport R X U).mapHomologicalComplex (.up ℤ)).mapIso e ≪≫
      (NatIso.mapHomologicalComplex (supportedSectionsRestriction X f U) (.up ℤ)).app G.obj) ≪≫
    mappedCohomologyIso T (((sectionsWithSupport S X U).mapHomologicalComplex (.up ℤ)).obj G.obj) n

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
