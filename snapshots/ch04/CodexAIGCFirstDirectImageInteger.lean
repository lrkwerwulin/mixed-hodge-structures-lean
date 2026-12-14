import CodexAIGCDivisorialCharacteristicPhaseMono
import CodexAIGCSNCCircleCokernelIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.FirstDirectImageInteger

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Identifies the original divisorial characteristic with the degree-one
cohomology of the integral Godement image of the actual open complement. -/
def iso : divisorialCharacteristic D ≅ (godementDirectImageConstant ℤ D).homology 1 := by
  let f := DivisorialCharacteristicPhase.characteristic D
  letI : Mono f := DivisorialCharacteristicPhaseMono.mono D
  letI : Epi f := DivisorialCharacteristicPhaseEpi.epi D
  letI : IsIso f := isIso_of_mono_of_epi f
  exact asIso f ≪≫ SNCCircleCokernelIso.iso D

#print axioms iso

end CodexAIGC.FirstDirectImageInteger
