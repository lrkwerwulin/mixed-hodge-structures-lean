import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Adjunction.Basic

/-! The actual adjunction correspondence on complex morphisms. Both directions
derive the differential compatibility from the original adjunction's naturality.
This is the correspondence needed for comparisons with different coefficients. -/
noncomputable section
universe u v u' v' w
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  {F : C ⥤ D} {G : D ⥤ C}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (adj : F ⊣ G) {ι : Type w} (c : ComplexShape ι)

def complexAdjoint {X : HomologicalComplex C c} {Y : HomologicalComplex D c}
    (f : X ⟶ (G.mapHomologicalComplex c).obj Y) :
    (F.mapHomologicalComplex c).obj X ⟶ Y where
  f i := (adj.homEquiv (X.X i) (Y.X i)).symm (f.f i)
  comm' i j _ :=
    (adj.homEquiv_naturality_right_square (X.d i j) (f.f j) (f.f i)
      (Y.d i j) (f.comm i j).symm).symm

def complexUnadjoint {X : HomologicalComplex C c} {Y : HomologicalComplex D c}
    (f : (F.mapHomologicalComplex c).obj X ⟶ Y) :
    X ⟶ (G.mapHomologicalComplex c).obj Y where
  f i := adj.homEquiv (X.X i) (Y.X i) (f.f i)
  comm' i j _ :=
    (adj.homEquiv_naturality_left_square (X.d i j) (f.f j) (f.f i)
      (Y.d i j) (f.comm i j).symm).symm

def complexHomEquiv (X : HomologicalComplex C c) (Y : HomologicalComplex D c) :
    ((F.mapHomologicalComplex c).obj X ⟶ Y) ≃
      (X ⟶ (G.mapHomologicalComplex c).obj Y) where
  toFun := complexUnadjoint adj c
  invFun := complexAdjoint adj c
  left_inv f := by
    ext i
    exact (adj.homEquiv (X.X i) (Y.X i)).symm_apply_apply (f.f i)
  right_inv f := by
    ext i
    exact (adj.homEquiv (X.X i) (Y.X i)).apply_symm_apply (f.f i)

@[simp] theorem complexHomEquiv_apply_f (X : HomologicalComplex C c)
    (Y : HomologicalComplex D c) (f : (F.mapHomologicalComplex c).obj X ⟶ Y) (i : ι) :
    ((complexHomEquiv adj c X Y) f).f i = adj.homEquiv (X.X i) (Y.X i) (f.f i) := rfl

@[simp] theorem complexHomEquiv_symm_apply_f (X : HomologicalComplex C c)
    (Y : HomologicalComplex D c) (f : X ⟶ (G.mapHomologicalComplex c).obj Y) (i : ι) :
    ((complexHomEquiv adj c X Y).symm f).f i =
      (adj.homEquiv (X.X i) (Y.X i)).symm (f.f i) := rfl

end CodexAIGC.MixedHodge.Comparison
