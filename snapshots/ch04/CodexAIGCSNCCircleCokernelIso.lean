import CodexAIGCGodementConnectingIsIso
import CodexAIGCRealGodementDirectImageVanishing
import CodexAIGCContinuousCircleSheafSequence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.SNCCircleCokernelIso

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeGodement MixedHodge.NativeModuleSheaves
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev complement := TopCat.of D.openComplement

abbrev circleQuotient :=
  (TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion).map
    (ContinuousCircleSheafSequence.sequence (complement D)).g

/-- The cokernel of the real-to-circle map on the actual open complement
is the first cohomology sheaf of the prescribed integral Godement image. -/
def iso : cokernel (circleQuotient D) ≅ (godementDirectImageConstant ℤ D).homology 1 := by
  let S := complement D
  let C := ContinuousCircleSheafSequence.sequence S
  let hC := ContinuousCircleSheafSequence.shortExact S
  let f := GodementDirectImageConnecting.ofCokernel ℤ D.inclusion C hC
  letI : IsIso f := GodementConnectingIsIso.isIso_ofCokernel ℤ D.inclusion C hC
    (RealGodementDirectImageVanishing.isZero D)
  let e : C.X₁ ≅ constantSheaf ℤ S := (LocallyConstantModuleSheaf.constantIso ℤ S).symm
  let H := resolutionFunctor ℤ S ⋙ (ComplexShape.embeddingUpNat.extendFunctor
    (ModuleSheaf ℤ S)) ⋙ DirectImageCochainFunctor.functor ℤ D.inclusion ⋙
      homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) 1
  exact asIso f ≪≫ H.mapIso e

#print axioms iso

end CodexAIGC.SNCCircleCokernelIso
