import CodexAIGCNativeSheafIntegerTateTensor
import CodexAIGCNativeModuleDerivedGlobalSections

/-! Prepared: actual rank-one Tate tensor commutes with additive sheaf
realization functors through genuine basis natural isomorphisms. Applying
this to Γ does not yet assert a derived Γ theorem for arbitrary complexes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafIntegerTate
open CategoryTheory CategoryTheory.Functor
variable (R : Type) [CommRing R] (X : TopCat) (k : ℤ)

def realizationTateNatIso (G : SheafCategory R X ⥤ ModuleCat R) :
    sheafFunctor R X k ⋙ G ≅ G ⋙ IntegerTateTensor.moduleFunctor R k :=
  isoWhiskerRight (sheafBasisNatIso R X k) G ≪≫ Functor.leftUnitor G ≪≫
    (Functor.rightUnitor G).symm ≪≫ isoWhiskerLeft G (IntegerTateTensor.basisNatIso R k).symm

def realizationTateComplexIso (G : SheafCategory R X ⥤ ModuleCat R) [G.Additive]
    (C : CochainComplex (SheafCategory R X) ℤ) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((complexFunctor R X k).obj C) ≅
      IntegerTateTensor.complex R k ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) :=
  (NatIso.mapHomologicalComplex (realizationTateNatIso R X k G) (ComplexShape.up ℤ)).app C

def globalSectionsTateNatIso :
    sheafFunctor R X k ⋙ NativeModuleSheaves.nativeGlobalSections R X ≅
      NativeModuleSheaves.nativeGlobalSections R X ⋙ IntegerTateTensor.moduleFunctor R k :=
  realizationTateNatIso R X k (NativeModuleSheaves.nativeGlobalSections R X)

def globalSectionsTateComplexIso (C : CochainComplex (SheafCategory R X) ℤ) :
    ((NativeModuleSheaves.nativeGlobalSections R X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((complexFunctor R X k).obj C) ≅
    IntegerTateTensor.complex R k
      (((NativeModuleSheaves.nativeGlobalSections R X).mapHomologicalComplex (ComplexShape.up ℤ)).obj C) :=
  realizationTateComplexIso R X k (NativeModuleSheaves.nativeGlobalSections R X) C

end CodexAIGC.MixedHodge.NativeSheafIntegerTate