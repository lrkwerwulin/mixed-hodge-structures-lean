import CodexAIGCDirectImageCochainFunctor
import CodexAIGCNativeComplexFunctorExtendIso
import CodexAIGCNativeGodementResolutionExactness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.GodementDirectImageDegreeZero

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeGodement
  MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {X Y : TopCat} (f : X ⟶ Y)

/-- Degree zero of the prescribed direct image of the Godement complex is
the ordinary direct image. The exact kernel is the native augmentation. -/
def iso (A : ModuleSheaf R X) :
    (directImageComplex R f (extendNat ((resolutionFunctor R X).obj A))).homology 0 ≅
      (TopCat.Sheaf.pushforward (ModuleCat R) f).obj A := by
  let F := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  let C := (resolutionFunctor R X).obj A
  let V := (F.mapHomologicalComplex (.up ℕ)).obj C
  let e := ComplexShape.embeddingUpNat
  let u := (augmentation R X).app A
  have hu : u ≫ C.d 0 1 = 0 := augmentation_differential_zero R X A
  have hv : F.map u ≫ V.d 0 1 = 0 := by
    change F.map u ≫ F.map (C.d 0 1) = 0
    rw [← F.map_comp, hu, F.map_zero]
  have hV : IsLimit (KernelFork.ofι (F.map u) hv) :=
    KernelFork.isLimitMapConeEquiv (KernelFork.ofι u hu) F
      (isLimitOfPreserves F (augmentation_kernel R X A))
  let E : directImageComplex R f (extendNat C) ≅ V.extend e :=
    DirectImageCochainFunctor.nativeIso R f (extendNat C) ≪≫
      nativeFunctorMapComplexExtendIso F C e
  exact ((homologyFunctor (ModuleSheaf R Y) (.up ℤ) 0).mapIso E) ≪≫
    V.extendHomologyIso e (show e.f 0 = 0 from rfl) ≪≫
    (asIso (V.homologyπ 0)).symm ≪≫
    (V.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso hV

#print axioms iso

end CodexAIGC.GodementDirectImageDegreeZero
