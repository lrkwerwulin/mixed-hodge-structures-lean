import CodexAIGCCh04DivisorialLogCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.DivisorialCharacteristicRawRepresentative

open CategoryTheory CategoryTheory.Limits TopologicalSpace
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev rawGroup := groupCompletionPresheaf (divisorialMonoidSheaf D)

local notation "J" => Opens.grothendieckTopology X.space
local notation "F" => presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℤ)
local notation "u" => groupCompletionMap (divisorialUnitsInclusion D)

/-- The canonical map from the original sectionwise group completion to
the divisorial characteristic, given by sheafification and the unit quotient. -/
def rawToCharacteristic : rawGroup D ⟶ (divisorialCharacteristic D).obj :=
  toSheafify J (rawGroup D) ≫ (cokernel.π u).hom

/-- A descended map on the characteristic is computed by its specified
presheaf map on every sectionwise group completion representative. -/
theorem formula (Q : ModuleSheaf ℤ X.space) (raw : rawGroup D ⟶ Q.obj)
    (w : u ≫ (F).map raw ≫ (sheafificationAdjunction J (ModuleCat ℤ)).counit.app Q = 0) :
    rawToCharacteristic D ≫
      (cokernel.desc u ((F).map raw ≫ (sheafificationAdjunction J (ModuleCat ℤ)).counit.app Q) w).hom =
      raw := by
  let p := cokernel.π u
  let a := (sheafificationAdjunction J (ModuleCat ℤ)).counit.app Q
  let q := cokernel.desc u ((F).map raw ≫ a) w
  have hp : p ≫ q = (F).map raw ≫ a := cokernel.π_desc _ _ _
  have h : p.hom ≫ q.hom = (sheafifyMap J raw) ≫ a.hom := congrArg (fun f => f.hom) hp
  change (toSheafify J (rawGroup D) ≫ p.hom) ≫ q.hom = raw
  rw [Category.assoc, h, ← Category.assoc, ← toSheafify_naturality, Category.assoc]
  have hc : toSheafify J Q.obj ≫ a.hom = 𝟙 Q.obj := by
    rw [sheafificationAdjunction_counit_app_val, toSheafify_sheafifyLift]
  rw [hc, Category.comp_id]

#print axioms formula

end CodexAIGC.DivisorialCharacteristicRawRepresentative
