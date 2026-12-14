import CodexAIGCGodementDirectImageDegreeZero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.GodementDirectImageDegreeOne

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeGodement
  MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {X Y : TopCat} (f : X ⟶ Y)

/-- The first cohomology sheaf of the prescribed Godement direct image is the
cokernel of the pushforward of the first augmentation quotient. -/
def iso (A : ModuleSheaf R X) :
    (directImageComplex R f (extendNat ((resolutionFunctor R X).obj A))).homology 1 ≅
      cokernel ((TopCat.Sheaf.pushforward (ModuleCat R) f).map
        ((quotientProjection R X).app A)) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  let C := (resolutionFunctor R X).obj A
  let V := (F.mapHomologicalComplex (.up ℕ)).obj C
  let B := (quotientFunctor R X).obj A
  let u := (augmentation R X).app B
  let p := (quotientProjection R X).app A
  let e := ComplexShape.embeddingUpNat
  have hu : u ≫ C.d 1 2 = 0 := augmentation_differential_zero R X B
  have hv : F.map u ≫ V.d 1 2 = 0 := by
    change F.map u ≫ F.map (C.d 1 2) = 0
    rw [← F.map_comp, hu, F.map_zero]
  have hV : IsLimit (KernelFork.ofι (F.map u) hv) :=
    KernelFork.isLimitMapConeEquiv (KernelFork.ofι u hu) F
      (isLimitOfPreserves F (augmentation_kernel R X B))
  let z := (V.cyclesIsKernel 1 2 (by simp)).conePointUniqueUpToIso hV
  have hz : z.hom ≫ F.map u = V.iCycles 1 := Fork.IsLimit.lift_ι hV
  letI : Mono u := augmentation_app_mono R X B
  have hD : V.toCycles 0 1 ≫ z.hom = (Iso.refl _).hom ≫ F.map p := by
    apply (cancel_mono (F.map u)).1
    rw [Category.assoc, hz, toCycles_i, Iso.refl_hom, Category.id_comp, ← F.map_comp]
    change F.map (C.d 0 1) = F.map (p ≫ u)
    exact congrArg F.map (resolutionFunctor_d R X A 0)
  let E : directImageComplex R f (extendNat C) ≅ V.extend e :=
    DirectImageCochainFunctor.nativeIso R f (extendNat C) ≪≫
      nativeFunctorMapComplexExtendIso F C e
  exact ((homologyFunctor (ModuleSheaf R Y) (.up ℤ) 1).mapIso E) ≪≫
    V.extendHomologyIso e (show e.f 1 = 1 from rfl) ≪≫
    (V.homologyIsCokernel 0 1 (by simp)).coconePointUniqueUpToIso
      (cokernelIsCokernel (V.toCycles 0 1)) ≪≫
    cokernel.mapIso (V.toCycles 0 1) (F.map p) (Iso.refl _) z hD

#print axioms iso

end CodexAIGC.GodementDirectImageDegreeOne

