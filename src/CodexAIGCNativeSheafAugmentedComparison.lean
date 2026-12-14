import CodexAIGCNativeSheafComparisonHypercohomologyMate
import CodexAIGCComparisonMappedRealization

/-! The actual coefficient-extended raw sheaf zigzag and its actual counit
augmentation in localization. Invertibility is a property, never assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def extendPlusFunctor : CochainComplex.Plus (ModuleSheaf R X) ⥤
    CochainComplex.Plus (ModuleSheaf S X) where
  obj C := ⟨(extendComplex X f).obj C.obj, by
    obtain ⟨d,hd⟩ := C.property
    letI := hd
    refine ⟨d, ?_⟩
    change CochainComplex.IsStrictlyGE
      (((extend X f).mapHomologicalComplex (.up ℤ)).obj C.obj) d
    infer_instance⟩
  map g := ObjectProperty.homMk ((extendComplex X f).map g.hom)
  map_id C := by ext i; simp [extendComplex]
  map_comp g h := by ext i; simp [extendComplex]

lemma extendPlusFunctor_quasiIso (hf : f.Flat)
    {C D : CochainComplex.Plus (ModuleSheaf R X)} (g : C ⟶ D)
    (hg : (CochainComplex.Plus.quasiIso (ModuleSheaf R X)) g) :
    (CochainComplex.Plus.quasiIso (ModuleSheaf S X)) ((extendPlusFunctor X f).map g) := by
  letI := nativeFlatExtension_preservesHomology X f hf
  letI : QuasiIso g.hom := hg
  change QuasiIso (((extend X f).mapHomologicalComplex (.up ℤ)).map g.hom)
  infer_instance

def plusCounit (D : CochainComplex.Plus (ModuleSheaf S X)) :
    (extendPlusFunctor X f).obj (restrictPlus X f D) ⟶ D :=
  ObjectProperty.homMk (complexCounit X f D.obj)

lemma plusLocalization_inverts (T : Type) [Ring T] :
    (CochainComplex.Plus.quasiIso (ModuleSheaf T X)).IsInvertedBy
      (CochainComplex.Plus.quasiIso (ModuleSheaf T X)).Q := by
  intro C D g hg
  exact Localization.inverts (CochainComplex.Plus.quasiIso (ModuleSheaf T X)).Q
    (CochainComplex.Plus.quasiIso (ModuleSheaf T X)) g hg

def sourceLinearSheafAugmentedMorphism (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)} {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D) :
    (CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.obj ((extendPlusFunctor X f).obj C) ⟶
      (CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.obj D :=
  (p.map (extendPlusFunctor X f) (extendPlusFunctor_quasiIso X f hf)).realize
    (CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q (plusLocalization_inverts X S) ≫
    (CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.map (plusCounit X f D)

end CodexAIGC.MixedHodge.NativeSheafCoefficients