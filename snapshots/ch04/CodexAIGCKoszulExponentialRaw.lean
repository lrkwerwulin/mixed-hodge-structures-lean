import CodexAIGCCh04KoszulTermStalk

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace CodexAIGC.KoszulRationalExponential

open MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves

variable {X : AnalyticManifold}

def raw (D : SimpleNormalCrossingDivisor X) :
    koszulHolomorphicRational X ⟶ koszulDivisorialRational D where
  app V := ModuleCat.ofHom (exponentialRationalRaw D V.unop)
  naturality := by
    intro U V j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    let G := groupCompletionPresheaf (divisorialMonoidSheaf D)
    have h := ConcreteCategory.congr_hom ((exponentialPresheaf D).naturality j) f
    change exponentialRaw D V.unop (functionRestrict X (leOfHom j.unop) f) =
      (G.map j) (exponentialRaw D U.unop f) at h
    change (1 : ℚ) ⊗ₜ[ℤ]
      exponentialRaw D V.unop (functionRestrict X (leOfHom j.unop) f) =
      ScalarTensorMap.map (G.map j).hom ((1 : ℚ) ⊗ₜ[ℤ] exponentialRaw D U.unop f)
    exact congrArg (fun g => (1 : ℚ) ⊗ₜ[ℤ] g) h

def stalk (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    (koszulHolomorphicRational X).stalk x ⟶ (koszulDivisorialRational D).stalk x :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map (raw D)

theorem stalk_germ (D : SimpleNormalCrossingDivisor X) (x : X.space)
    (V : Opens X.space) (hx : x ∈ V) (f : HolomorphicFunction X V) :
    stalk D x ((koszulHolomorphicRational X).germ V x hx f) =
      (koszulDivisorialRational D).germ V x hx (exponentialRationalRaw D V f) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx (raw D) f

end CodexAIGC.KoszulRationalExponential

#print axioms CodexAIGC.KoszulRationalExponential.stalk_germ
