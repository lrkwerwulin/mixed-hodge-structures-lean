import CodexAIGCComparisonChainMorphisms
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! Book Definition 2.31 on actual bounded-below cochain complexes in
any abelian category, with the genuine mathlib derived-category realization. -/
noncomputable section
universe u v w
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable (C : Type u) [Category.{v} C] [Abelian C]

structure BoundedCochain where
  complex : CochainComplex C ℤ
  boundedBelow : ∃ N : ℤ, complex.IsStrictlyGE N

namespace BoundedCochain
instance : Category (BoundedCochain C) where
  Hom X Y := X.complex ⟶ Y.complex
  id X := 𝟙 X.complex
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

def forget : BoundedCochain C ⥤ CochainComplex C ℤ where
  obj X := X.complex
  map f := f

def quasiIso : MorphismProperty (BoundedCochain C) := fun X Y f =>
  QuasiIso (f : X.complex ⟶ Y.complex)

abbrev PseudoMorphism (X Y : BoundedCochain C) := Comparison.PseudoMorphism (quasiIso C) X Y

variable [HasDerivedCategory.{w} C]

def derivedFunctor : BoundedCochain C ⥤ DerivedCategory C := forget C ⋙ DerivedCategory.Q

theorem quasiIso_inverted : (quasiIso C).IsInvertedBy (derivedFunctor C) := by
  intro X Y f hf
  letI : QuasiIso (f : X.complex ⟶ Y.complex) := hf
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map (f : X.complex ⟶ Y.complex)))

def derivedMorphism {X Y : BoundedCochain C} (p : PseudoMorphism C X Y) :
    DerivedCategory.Q.obj X.complex ⟶ DerivedCategory.Q.obj Y.complex :=
  p.realize (derivedFunctor C) (quasiIso_inverted C)

def derivedIso {X Y : BoundedCochain C} (p : PseudoMorphism C X Y)
    (hp : p.IsPseudoIso) : DerivedCategory.Q.obj X.complex ≅ DerivedCategory.Q.obj Y.complex := by
  letI : IsIso (derivedMorphism C p) :=
    p.isIso_realize hp (derivedFunctor C) (quasiIso_inverted C)
  exact asIso (derivedMorphism C p)

@[simp] theorem derivedIso_hom {X Y : BoundedCochain C} (p : PseudoMorphism C X Y)
    (hp : p.IsPseudoIso) : (derivedIso C p hp).hom=derivedMorphism C p := rfl

end BoundedCochain
end CodexAIGC.MixedHodge.Comparison
