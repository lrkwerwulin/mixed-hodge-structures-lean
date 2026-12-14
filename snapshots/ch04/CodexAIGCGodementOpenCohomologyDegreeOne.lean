import CodexAIGCGodementDirectImageDegreeOne
import CodexAIGCPetersSteenbrinkCh04CanonicalDirectImage
import CodexAIGCNativeGodementObjectComputation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.GodementOpenCohomologyDegreeOne

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
  MixedHodge.NativeGodement MixedHodge.NativeModuleSheaves
  MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {X : TopCat} (O : Opens X)

/-- On an open, the first cohomology of the sections of the original
Godement resolution is the cokernel of the evaluated augmentation quotient. -/
def iso (A : ModuleSheaf R X) :
    (((evaluationSheafFunctor R X O).mapHomologicalComplex (.up ℤ)).obj
      (nativeGodementObjectBoundedComplex R X A).obj).homology 1 ≅
      cokernel ((evaluationSheafFunctor R X O).map ((quotientProjection R X).app A)) := by
  let F := evaluationSheafFunctor R X O
  letI : PreservesLimits F := by dsimp [F, evaluationSheafFunctor]; infer_instance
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
    KernelFork.mapIsLimit (c := KernelFork.ofι u hu) (augmentation_kernel R X B) F
  let z := (V.cyclesIsKernel 1 2 (by simp)).conePointUniqueUpToIso hV
  have hz : z.hom ≫ F.map u = V.iCycles 1 := Fork.IsLimit.lift_ι hV
  letI : Mono u := augmentation_app_mono R X B
  have hD : V.toCycles 0 1 ≫ z.hom = (Iso.refl _).hom ≫ F.map p := by
    apply (cancel_mono (F.map u)).1
    rw [Category.assoc, hz, toCycles_i, Iso.refl_hom, Category.id_comp, ← F.map_comp]
    change F.map (C.d 0 1) = F.map (p ≫ u)
    exact congrArg F.map (resolutionFunctor_d R X A 0)
  exact ((homologyFunctor (ModuleCat R) (.up ℤ) 1).mapIso
      (nativeFunctorMapComplexExtendIso F C e)) ≪≫
    V.extendHomologyIso e (show e.f 1 = 1 from rfl) ≪≫
    (V.homologyIsCokernel 0 1 (by simp)).coconePointUniqueUpToIso
      (cokernelIsCokernel (V.toCycles 0 1)) ≪≫
    cokernel.mapIso (V.toCycles 0 1) (F.map p) (Iso.refl _) z hD

#print axioms iso

end CodexAIGC.GodementOpenCohomologyDegreeOne
