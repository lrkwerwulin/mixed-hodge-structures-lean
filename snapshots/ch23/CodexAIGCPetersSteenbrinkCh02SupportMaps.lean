import CodexAIGCPetersSteenbrinkCh02CohomologyWithSupports
import CodexAIGCNativeGlobalSectionsScalarComparison
import CodexAIGCNativeSheafComparisonHypercohomologyMate

/-! Maps that enlarge the support or forget it, on the actual Godement
hypercohomology. These are the vertical maps of the diagrams in §2.4. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open NativeModuleSheaves NativeSheafCoefficients

variable (R : Type) [CommRing R] (X : TopCat) {U V : Opens X}

private def supportedInWhole (U : Opens X) (F : ModuleSheaf R X) :
    (sectionsWithSupport R X U).obj F ⟶ F.obj.obj (op ⊤) :=
  kernel.ι (F.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op)

private def forgetSupportedSections (U : Opens X) :
    sectionsWithSupport R X U ⟶ nativeGlobalSections R X where
  app F := supportedInWhole R X U F ≫ (globalSectionsWholeIso X R).inv.app F
  naturality := by sorry

private def extendSupportedSections (h : V ≤ U) :
    sectionsWithSupport R X U ⟶ sectionsWithSupport R X V where
  app F := kernel.lift _ (supportedInWhole R X U F) (by
    let i : U ⟶ (⊤ : Opens X) := homOfLE le_top
    let j : V ⟶ U := homOfLE h
    change supportedInWhole R X U F ≫ F.obj.map (i.op ≫ j.op) = 0
    rw [Functor.map_comp, ← Category.assoc]
    change (kernel.ι (F.obj.map i.op) ≫ F.obj.map i.op) ≫ F.obj.map j.op = 0
    rw [kernel.condition, zero_comp])
  naturality := by sorry

/-- The actual inclusion of the Godement cochains with support. -/
def supportedToGlobalGodement (U : Opens X) (K : CochainComplex.Plus (ModuleSheaf R X)) :
    (supportedGodementComplex R X U).obj K ⟶
      ((nativeGodementSectionsBoundedFunctor R X).obj K).complex :=
  (NatTrans.mapHomologicalComplex (forgetSupportedSections R X U) (.up ℤ)).app
    ((nativeBoundedGodementTotalFunctor R X).obj K).obj

/-- The actual morphism forgetting support in X∖U. -/
def forgetSupports (U : Opens X) (K : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (supportedHypercohomology R X U n).obj K ⟶ (hypercohomologyComparisonFunctor X R n).obj K :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) n).map
    (supportedToGlobalGodement R X U K) ≫
    (nativeGodementHypercohomologyComputedIso R X K n).inv

/-- If V⊆U, this is the actual enlargement of support from X∖U to X∖V. -/
def enlargeSupports (h : V ≤ U) (K : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (supportedHypercohomology R X U n).obj K ⟶ (supportedHypercohomology R X V n).obj K :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) n).map
    ((NatTrans.mapHomologicalComplex (extendSupportedSections R X h) (.up ℤ)).app
      ((nativeBoundedGodementTotalFunctor R X).obj K).obj)

theorem enlargeSupports_forget (h : V ≤ U) (K : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    enlargeSupports R X h K n ≫ forgetSupports R X V K n = forgetSupports R X U K n := by
  sorry

theorem forgetSupports_naturality (U : Opens X) {K L : CochainComplex.Plus (ModuleSheaf R X)}
    (f : K ⟶ L) (n : ℤ) :
    (supportedHypercohomology R X U n).map f ≫ forgetSupports R X U L n =
      forgetSupports R X U K n ≫ (hypercohomologyComparisonFunctor X R n).map f := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
