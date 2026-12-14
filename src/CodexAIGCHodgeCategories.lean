import CodexAIGCPureSubquotients
import CodexAIGCMixedGradedMorphisms
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Bundled rational Hodge categories and faithful forgetful functors.
Abelian instances and categorical universal properties are further targets. -/

noncomputable section

universe u

namespace CodexAIGC.MixedHodge

open CategoryTheory

/-- Finite dimensional rational pure Hodge structures of a fixed weight. -/
structure PureHodgeCat (k : ℤ) where
  carrier : ModuleCat.{u} ℚ
  [finite : FiniteDimensional ℚ carrier]
  hodge : PureHodgeStructure carrier k

attribute [instance] PureHodgeCat.finite

namespace PureHodgeCat

variable (k : ℤ)

instance : Category (PureHodgeCat.{u} k) where
  Hom X Y := PureHodgeMorphism X.hodge Y.hodge
  id X := PureHodgeMorphism.id X.hodge
  comp f g := PureHodgeMorphism.comp g f
  id_comp f := by apply pureHodgeMorphism_ext; ext x; rfl
  comp_id f := by apply pureHodgeMorphism_ext; ext x; rfl
  assoc f g h := by apply pureHodgeMorphism_ext; ext x; rfl

/-- The underlying rational vector space and the underlying rational linear map. -/
def forget : PureHodgeCat.{u} k ⥤ ModuleCat.{u} ℚ where
  obj X := X.carrier
  map f := ModuleCat.ofHom f.linear

instance : (forget k).Faithful where
  map_injective := by
    intro X Y f g h
    apply pureHodgeMorphism_ext
    exact congrArg (fun (a : X.carrier ⟶ Y.carrier) => a.hom) h

end PureHodgeCat

/-- Finite dimensional rational mixed Hodge structures. -/
structure MixedHodgeCat where
  carrier : ModuleCat.{u} ℚ
  [finite : FiniteDimensional ℚ carrier]
  hodge : MixedHodgeStructure carrier

attribute [instance] MixedHodgeCat.finite

theorem mixedHodgeMorphism_ext {V V' : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
    {H : MixedHodgeStructure V} {H' : MixedHodgeStructure V'}
    {f g : MixedHodgeMorphism H H'} (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

namespace MixedHodgeCat

instance : Category MixedHodgeCat.{u} where
  Hom X Y := MixedHodgeMorphism X.hodge Y.hodge
  id X := MixedHodgeMorphism.id X.hodge
  comp f g := MixedHodgeMorphism.comp g f
  id_comp f := by apply mixedHodgeMorphism_ext; ext x; rfl
  comp_id f := by apply mixedHodgeMorphism_ext; ext x; rfl
  assoc f g h := by apply mixedHodgeMorphism_ext; ext x; rfl

def forget : MixedHodgeCat.{u} ⥤ ModuleCat.{u} ℚ where
  obj X := X.carrier
  map f := ModuleCat.ofHom f.linear

instance : forget.Faithful where
  map_injective := by
    intro X Y f g h
    apply mixedHodgeMorphism_ext
    exact congrArg (fun (a : X.carrier ⟶ Y.carrier) => a.hom) h

end MixedHodgeCat

end CodexAIGC.MixedHodge
