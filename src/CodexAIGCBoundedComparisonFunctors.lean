import CodexAIGCBoundedComparisonNaturality
import Mathlib.Algebra.Homology.QuasiIso

/-! Actual additive homology-preserving functors act on bounded-below
cochain comparison chains and preserve pseudo-isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v u' v'
namespace CodexAIGC.MixedHodge.Comparison.BoundedCochain
open CategoryTheory
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

def mapFunctor : BoundedCochain C ⥤ BoundedCochain D where
  obj X := {
    complex := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X.complex
    boundedBelow := by
      obtain ⟨N,hN⟩ := X.boundedBelow
      letI := hN
      exact ⟨N,inferInstance⟩ }
  map f := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f
  map_id X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map_id X.complex
  map_comp f g := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp f g

variable [F.PreservesHomology]

theorem mapFunctor_quasiIso {X Y : BoundedCochain C} (f : X ⟶ Y)
    (hf : quasiIso C f) : quasiIso D ((mapFunctor F).map f) := by
  letI : QuasiIso (f : X.complex ⟶ Y.complex) := hf
  exact inferInstanceAs (QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (f : X.complex ⟶ Y.complex)))

def mapPseudoMorphism {X Y : BoundedCochain C} (p : PseudoMorphism C X Y) :
    PseudoMorphism D ((mapFunctor F).obj X) ((mapFunctor F).obj Y) where
  intermediate := (mapFunctor F).obj p.intermediate
  first := (mapFunctor F).map p.first
  shape := p.shape
  tail := p.tail.map (mapFunctor F) (quasiIso D) (mapFunctor_quasiIso F)

theorem mapPseudoMorphism_isPseudoIso {X Y : BoundedCochain C}
    (p : PseudoMorphism C X Y) (hp : p.IsPseudoIso) : (mapPseudoMorphism F p).IsPseudoIso :=
  mapFunctor_quasiIso F p.first hp

end CodexAIGC.MixedHodge.Comparison.BoundedCochain
