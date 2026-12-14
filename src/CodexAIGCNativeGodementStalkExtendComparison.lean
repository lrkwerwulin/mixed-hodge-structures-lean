import CodexAIGCNativeGodementStalkComplexFunctor
import CodexAIGCNativeComplexFunctorExtendNaturality

/-! Actual: genuine natural exchange of stalk and integer
zero-extension for the actual Godement resolution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
open NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def extendedResolutionStalkFunctor (x : X) :
    SheafCategory R X ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  resolutionFunctor R X ⋙
    ComplexShape.embeddingUpNat.extendFunctor (SheafCategory R X) ⋙
    (godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)

instance extendedResolutionStalkFunctor_additive (x : X) :
    (extendedResolutionStalkFunctor R X x).Additive := by
  unfold extendedResolutionStalkFunctor
  infer_instance

def extendedResolutionStalkIso (x : X) :
    extendedResolutionStalkFunctor R X x ≅
      integerStalkResolutionFunctor R X x :=
  NatIso.ofComponents
    (fun A => nativeFunctorMapComplexExtendIso
      (godementStalkFunctor R X x) ((resolutionFunctor R X).obj A)
      ComplexShape.embeddingUpNat)
    (fun f => nativeFunctorMapComplexExtendIso_naturality
      (godementStalkFunctor R X x) ComplexShape.embeddingUpNat
      ((resolutionFunctor R X).map f))

end CodexAIGC.MixedHodge.NativeGodement



