import CodexAIGCComparisonChainMorphisms
import CodexAIGCComparisonMappedHom
import CodexAIGCComparisonRetargetIso
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso

/-! Apply actual mapping cones to every square in a comparison diagram.
The maps have the two specified diagonal blocks in each degree. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

def cochainQuasiIso : MorphismProperty (CochainComplex C ℤ) := fun _ _ f => QuasiIso f

def strictConeMap {A B A' B' : CochainComplex C ℤ}
    (f : A ⟶ B) (g : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g) :
    CochainComplex.mappingCone f ⟶ CochainComplex.mappingCone g where
  f i := (homotopyCofiber.XIsoBiprod f i (i+1) rfl).hom ≫
    biprod.map (a.f (i+1)) (b.f i) ≫ (homotopyCofiber.XIsoBiprod g i (i+1) rfl).inv
  comm' := by sorry

theorem strictConeMap_quasiIso {A B A' B' : CochainComplex C ℤ}
    (f : A ⟶ B) (g : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (h : f ≫ b = a ≫ g) (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (strictConeMap f g a b h) := by
  sorry

namespace Chain

def Hom.mappingCones {s : Shape} {A B A' B' : CochainComplex C ℤ}
    {c : Chain cochainQuasiIso s A B} {d : Chain cochainQuasiIso s A' B'}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : Hom cochainQuasiIso c d a b) :
    Chain cochainQuasiIso s (CochainComplex.mappingCone a) (CochainComplex.mappingCone b) := by
  induction h with
  | nil a => exact .nil _
  | @forward s A M B A' M' B' f f' hf hf' tail tail' a b w square rest ih =>
      exact .forward (strictConeMap a w f f' square)
        (strictConeMap_quasiIso a w f f' square hf hf') ih
  | @backward s A M B A' M' B' f f' hf hf' tail tail' a b w square rest ih =>
      exact .backward (strictConeMap w a f f' square)
        (strictConeMap_quasiIso w a f f' square hf hf') ih

end Chain
namespace PseudoMorphism

def Hom.mappingCones {A B A' B' : CochainComplex C ℤ}
    {p : PseudoMorphism cochainQuasiIso A B} {q : PseudoMorphism cochainQuasiIso A' B'}
    (h : Hom p q) :
    PseudoMorphism cochainQuasiIso (CochainComplex.mappingCone h.source)
      (CochainComplex.mappingCone h.target) where
  intermediate := CochainComplex.mappingCone h.intermediate
  first := strictConeMap h.source h.intermediate p.first q.first h.first_square
  shape := q.shape
  tail := h.tail.mappingCones

end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison
