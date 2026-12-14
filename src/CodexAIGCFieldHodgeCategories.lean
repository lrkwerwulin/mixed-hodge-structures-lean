import CodexAIGCFieldPureSubquotients
import CodexAIGCFieldMixedGradedMorphisms
import Mathlib.Algebra.Category.ModuleCat.Basic
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
/-- Finite dimensional rational mixed Hodge structures. -/
structure FieldMixedHodgeCat (K : Type*) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] where
  carrier : ModuleCat.{u} K
  [finite : FiniteDimensional K carrier]
  hodge : FieldMixedHodgeStructure K carrier

attribute [instance] FieldMixedHodgeCat.finite

theorem fieldMixedHodgeMorphism_ext {V V' : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}
    {f g : FieldMixedHodgeMorphism H H'} (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

namespace FieldMixedHodgeCat

instance : Category (FieldMixedHodgeCat.{u} K) where
  Hom X Y := FieldMixedHodgeMorphism X.hodge Y.hodge
  id X := FieldMixedHodgeMorphism.id X.hodge
  comp f g := FieldMixedHodgeMorphism.comp g f
  id_comp f := by apply fieldMixedHodgeMorphism_ext; ext x; rfl
  comp_id f := by apply fieldMixedHodgeMorphism_ext; ext x; rfl
  assoc f g h := by apply fieldMixedHodgeMorphism_ext; ext x; rfl

def forget : (FieldMixedHodgeCat.{u} K) ⥤ ModuleCat.{u} K where
  obj X := X.carrier
  map f := ModuleCat.ofHom f.linear

instance : (forget (K:=K)).Faithful where
  map_injective := by
    intro X Y f g h
    apply fieldMixedHodgeMorphism_ext
    exact congrArg (fun (a : X.carrier ⟶ Y.carrier) => a.hom) h

end FieldMixedHodgeCat

end CodexAIGC.MixedHodge
