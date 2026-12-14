import CodexAIGCComplexAdjunction
import CodexAIGCFlatComparisonExtension

/-! Comparisons between different coefficient rings. The first arrow is linear
over the source ring; the tail consists of genuine target-linear quasi-isomorphisms.
The scalar-extended comparison uses the actual adjoint of the first arrow. -/
noncomputable section
universe u w
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory CategoryTheory.Limits
variable {R S : Type u} [CommRing R] [CommRing S]

def restrictBoundedCochain (f : R →+* S) :
    BoundedCochain (ModuleCat.{u} S) ⥤ BoundedCochain (ModuleCat.{u} R) :=
  BoundedCochain.mapFunctor (ModuleCat.restrictScalars.{u,u,u} f)

theorem restrictScalars_preservesHomology (f : R →+* S) :
    (ModuleCat.restrictScalars.{u,u,u} f).PreservesHomology := by
  infer_instance

theorem restrictBoundedCochain_quasiIso (f : R →+* S)
    {X Y : BoundedCochain (ModuleCat.{u} S)} (g : X ⟶ Y)
    (hg : BoundedCochain.quasiIso (ModuleCat.{u} S) g) :
    BoundedCochain.quasiIso (ModuleCat.{u} R) ((restrictBoundedCochain f).map g) := by
  letI := restrictScalars_preservesHomology f
  exact BoundedCochain.mapFunctor_quasiIso (ModuleCat.restrictScalars f) g hg

structure CoefficientPseudoMorphism (f : R →+* S)
    (X : BoundedCochain (ModuleCat.{u} R))
    (Y : BoundedCochain (ModuleCat.{u} S)) where
  intermediate : BoundedCochain (ModuleCat.{u} S)
  first : X ⟶ (restrictBoundedCochain f).obj intermediate
  shape : Shape
  tail : Chain (BoundedCochain.quasiIso (ModuleCat.{u} S)) shape intermediate Y

namespace CoefficientPseudoMorphism
variable {f : R →+* S}
  {X : BoundedCochain (ModuleCat.{u} R)}
  {Y : BoundedCochain (ModuleCat.{u} S)}

def adjointFirst (p : CoefficientPseudoMorphism f X Y) :
    (extendBoundedCochain f).obj X ⟶ p.intermediate :=
  complexAdjoint (ModuleCat.extendRestrictScalarsAdj f) (ComplexShape.up ℤ) p.first

def extended (p : CoefficientPseudoMorphism f X Y) :
    BoundedCochain.PseudoMorphism (ModuleCat.{u} S) ((extendBoundedCochain f).obj X) Y where
  intermediate := p.intermediate
  first := p.adjointFirst
  shape := p.shape
  tail := p.tail

def IsPseudoIso (p : CoefficientPseudoMorphism f X Y) : Prop := p.extended.IsPseudoIso

theorem isPseudoIso_iff (p : CoefficientPseudoMorphism f X Y) :
    p.IsPseudoIso ↔ QuasiIso p.adjointFirst := Iff.rfl

def underlying (p : CoefficientPseudoMorphism f X Y) :
    BoundedCochain.PseudoMorphism (ModuleCat.{u} R) X ((restrictBoundedCochain f).obj Y) where
  intermediate := (restrictBoundedCochain f).obj p.intermediate
  first := p.first
  shape := p.shape
  tail := p.tail.map (restrictBoundedCochain f)
    (BoundedCochain.quasiIso (ModuleCat.{u} R)) (restrictBoundedCochain_quasiIso f)

@[simp] theorem first_recovered (p : CoefficientPseudoMorphism f X Y) :
    complexUnadjoint (ModuleCat.extendRestrictScalarsAdj f) (ComplexShape.up ℤ)
      p.adjointFirst = p.first := by
  exact (complexHomEquiv (ModuleCat.extendRestrictScalarsAdj f) (ComplexShape.up ℤ)
    X.complex p.intermediate.complex).apply_symm_apply p.first

variable [HasDerivedCategory.{w} (ModuleCat.{u} S)]

def derivedMorphism (p : CoefficientPseudoMorphism f X Y) :
    DerivedCategory.Q.obj ((extendBoundedCochain f).obj X).complex ⟶
      DerivedCategory.Q.obj Y.complex :=
  BoundedCochain.derivedMorphism (ModuleCat.{u} S) p.extended

def derivedIso (p : CoefficientPseudoMorphism f X Y) (hp : p.IsPseudoIso) :
    DerivedCategory.Q.obj ((extendBoundedCochain f).obj X).complex ≅
      DerivedCategory.Q.obj Y.complex :=
  BoundedCochain.derivedIso (ModuleCat.{u} S) p.extended hp

@[simp] theorem derivedIso_hom (p : CoefficientPseudoMorphism f X Y) (hp : p.IsPseudoIso) :
    (p.derivedIso hp).hom = p.derivedMorphism := rfl

end CoefficientPseudoMorphism
end CodexAIGC.MixedHodge.Comparison
