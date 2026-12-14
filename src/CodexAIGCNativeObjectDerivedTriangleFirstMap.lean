import CodexAIGCNativeObjectDerivedGlobalSectionsConnecting

/-! Prepared, unverified: the first actual triangle arrow induces the
actual R^nΓ map of the source short exact sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeObjectDerivedTriangleSecondIso
    (S : ShortComplex (ModuleSheaf R X)) (n : ℕ) :
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)).obj
      (nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)).obj₂ ≅
      (nativeDerivedGlobalSections R X n).obj S.X₂ :=
  (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)).mapIso
    ((nativeComplexDerivedGlobalSectionsFactors R X).app
      (nativeSheafObjectAsBoundedComplex R X S.X₂)).symm ≪≫
    nativeObjectComplexDerivedGlobalSectionsIso R X S.X₂ n

lemma nativeObjectDerivedTriangleFirstMap_square
    (S : ShortComplex (ModuleSheaf R X)) (n : ℕ) :
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)).map
      (nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)).mor₁ ≫
      (nativeObjectDerivedTriangleSecondIso R X S n).hom =
    (nativeObjectDerivedTriangleFirstIso R X S n).hom ≫
      (nativeDerivedGlobalSections R X n).map S.f := by
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)
  have h₁ := congrArg H.map
    ((nativeComplexDerivedGlobalSectionsFactors R X).inv.naturality
      (nativeObjectSESFirstMap R X S))
  simp only [Functor.comp_map, Functor.map_comp] at h₁
  have h₂ := nativeObjectComplexDerivedGlobalSectionsIso_naturality R X S.f n
  have q₁ := congrArg (fun t => t ≫
    (nativeObjectComplexDerivedGlobalSectionsIso R X S.X₂ n).hom) h₁
  have q₂ := congrArg (fun t => H.map
    ((nativeComplexDerivedGlobalSectionsFactors R X).inv.app
      (nativeSheafObjectAsBoundedComplex R X S.X₁)) ≫ t) h₂
  simp only [Category.assoc] at q₁ q₂
  convert q₁.trans q₂ using 1
  all_goals try simp only [nativeObjectDerivedTriangleFirstIso,
    nativeObjectDerivedTriangleSecondIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc]
  all_goals try simp [nativeGlobalSectionsReplacementTriangle,
    CochainComplex.mappingCone.triangleh, nativeReplacementChainMap_class,
    nativeObjectSESFirstMap, nativeBoundedBelowGlobalSectionsFunctor,
    nativeBoundedBelowResolutionFunctor]
  all_goals try rw [← nativeReplacementChainMap_class R X
    (nativeSheafObjectAsBoundedComplexMap R X S.f), Functor.mapHomotopyCategory_map]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeModuleSheaves
