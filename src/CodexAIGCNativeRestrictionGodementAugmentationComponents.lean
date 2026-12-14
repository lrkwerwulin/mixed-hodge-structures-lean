import CodexAIGCNativeRestrictionGodementTotal
import CodexAIGCNativeGodementCanonicalTotalAugmentation

/-! Actual: generator formulas for the genuine restriction
comparison and the canonical total Godement augmentation. No compatibility
square or comparison isomorphism is supplied as a hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

local instance (priority := 10000) augmentationTotalExists {A : Type} [CommRing A]
    (B : HomologicalComplex₂ (ModuleSheaf A X) (.up ℤ) (.up ℤ)) :
    B.HasTotal (.up ℤ) := integerBicomplex_hasTotal A X B

lemma restrictGodementTotalIso_inclusion
    (K : CochainComplex (ModuleSheaf S X) ℤ) (i j n : ℤ)
    (hn : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n) :
    (restrict X f).map
        (((integerBicomplexFunctor S X).obj K).ιTotal (.up ℤ) i j n hn) ≫
      (restrictGodementTotalIso X f K).hom.f n =
    ((restrictIntegerGodementNatIso X f).hom.app (K.X i)).f j ≫
      (((integerBicomplexFunctor R X).obj
        (((restrict X f).mapHomologicalComplex (.up ℤ)).obj K)).ιTotal
          (.up ℤ) i j n hn) := by
  change (restrict X f).map
      (((integerBicomplexFunctor S X).obj K).ιTotal (.up ℤ) i j n hn) ≫
    ((restrictTotalDegreeIso X f ((integerBicomplexFunctor S X).obj K) n).hom ≫
      (HomologicalComplex₂.total.map
        ((restrictGodementBicomplexNatIso X f).hom.app K) (.up ℤ)).f n) = _
  rw [← Category.assoc, restrictTotalDegreeIso_inclusion,
    HomologicalComplex₂.ιTotal_map]
  rfl

lemma nativeGodementTotalAugmentation_degree
    (A : Type) [CommRing A] (K : CochainComplex (ModuleSheaf A X) ℤ) (n : ℤ) :
    ((nativeGodementTotalAugmentation A X).app K).f n =
    (nativeGodementIntegerSingleZeroNatIso A X).inv.app (K.X n) ≫
      ((integerResolutionAugmentation A X).app (K.X n)).f 0 ≫
      (((integerBicomplexFunctor A X).obj K).ιTotal (.up ℤ) n 0 n (by simp)) := by
  change ((nativeGodementIntegerSingleZeroNatIso A X).inv.app (K.X n) ≫
      (((integerSingleColumnFunctor A X).obj K).ιTotal (.up ℤ) n 0 n (by simp))) ≫
    (HomologicalComplex₂.total.map
      ((integerBicomplexAugmentation A X).app K) (.up ℤ)).f n = _
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients
