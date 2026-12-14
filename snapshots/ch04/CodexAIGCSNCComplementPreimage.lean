import CodexAIGCPetersSteenbrinkCh04Sec01Statements

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.SNCComplementPreimage

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04

def preimageHomeomorph {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (W : Opens X.space) :
    (Opens.comap D.inclusion.hom W) ≃ₜ (W ⊓ D.openComplement : Opens X.space) where
  toFun y := ⟨y.val.val, y.property, y.val.property⟩
  invFun y := ⟨⟨y.val,y.property.2⟩,y.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

#print axioms preimageHomeomorph

end CodexAIGC.SNCComplementPreimage
