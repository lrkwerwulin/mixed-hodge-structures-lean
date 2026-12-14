import CodexAIGCKoszulStalkCokernel
import CodexAIGCSheafifiedLocalExactness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace CodexAIGC.KoszulRationalExponential

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold}

private abbrev F (X : AnalyticManifold) := SheafifiedLocalExactness.sheafify ℚ X.space

private theorem sheaf_comp (D : SimpleNormalCrossingDivisor X) :
    exponentialRationalSheaf D ≫ (divisorialSheafIso D).hom =
      (holomorphicSheafIso X).hom ≫ (F X).map (raw D) :=
  (sheaf_comm D).symm

/-- The global exponential kernel is the sheafification of the presheaf kernel. -/
def kernelSheafIso (D : SimpleNormalCrossingDivisor X) :
    (F X).obj (kernel (raw D)) ≅ kernel (exponentialRationalSheaf D) :=
  PreservesKernel.iso (F X) (raw D) ≪≫
    (kernel.mapIso (exponentialRationalSheaf D) ((F X).map (raw D))
      (holomorphicSheafIso X) (divisorialSheafIso D) (sheaf_comp D)).symm

/-- The global exponential cokernel is the sheafification of the presheaf
cokernel, with the original rational scalar extension. -/
def cokernelSheafIso (D : SimpleNormalCrossingDivisor X) :
    (F X).obj (cokernel (raw D)) ≅ cokernel (exponentialRationalSheaf D) := by
  letI : (F X).IsLeftAdjoint :=
    (sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).isLeftAdjoint
  exact PreservesCokernel.iso (F X) (raw D) ≪≫
    (cokernel.mapIso (exponentialRationalSheaf D) ((F X).map (raw D))
      (holomorphicSheafIso X) (divisorialSheafIso D) (sheaf_comp D)).symm

#print axioms kernelSheafIso
#print axioms cokernelSheafIso

end CodexAIGC.KoszulRationalExponential

