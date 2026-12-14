import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Stalks

noncomputable section
set_option autoImplicit false
open CategoryTheory CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def moduleSheafStalk (R : Type) [CommRing R] {T : TopCat}
    (A : ModuleSheaf R T) (x : T) : ModuleCat R :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj A.obj

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.moduleSheafStalk
