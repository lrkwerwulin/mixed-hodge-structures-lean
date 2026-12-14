import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!  the actual Čech nerve of E → Unit, with the
split section a, has the native extra degeneracy and its free-module
alternating-face complex is genuinely homotopy equivalent to single₀.
This is an affine vertex-tuple backend, not contraction of arbitrary
smooth singular chains or a small-chain quasi-isomorphism. The tuple
dictionary and convex-affine realization remain separate bridges. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AffineVertexChains
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
universe u

def vertexArrow (E : Type u) : Arrow (Type u) :=
  Arrow.mk (↾fun _ : E => (PUnit.unit : PUnit.{u+1}))

def vertexSection {E : Type u} (a : E) : SplitEpi (vertexArrow E).hom where
  section_ := ↾fun _ => a
  id := by ext x; cases x; rfl

def vertexAugmented (E : Type u) : SimplicialObject.Augmented (Type u) :=
  (vertexArrow E).augmentedCechNerve

def vertexExtraDegeneracy {E : Type u} (a : E) :
    SimplicialObject.Augmented.ExtraDegeneracy (vertexAugmented E) :=
  Arrow.AugmentedCechNerve.extraDegeneracy (vertexArrow E) (vertexSection a)

def vertexFreeFunctor (R : Type u) [Ring R] : Type u ⥤ ModuleCat.{u} R :=
  sigmaConst.obj (ModuleCat.of R R)

def vertexModuleAugmented (R : Type u) [Ring R] (E : Type u) :
    SimplicialObject.Augmented (ModuleCat.{u} R) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (vertexFreeFunctor R)).obj
    (vertexAugmented E)

def vertexChainHomotopyEquiv (R : Type u) [Ring R] {E : Type u} (a : E) :
    HomotopyEquiv
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (vertexModuleAugmented R E).left)
      ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (vertexModuleAugmented R E).right) :=
  ((vertexExtraDegeneracy a).map (vertexFreeFunctor R)).homotopyEquiv

lemma vertexExtraDegeneracy_first {E : Type u} (a : E) (n : ℕ) :
    (vertexExtraDegeneracy a).s n ≫ WidePullback.π _ 0 =
      WidePullback.base (B := (vertexArrow E).right)
        (objs := fun _ : Fin (n+1) => E) (arrows := fun _ => (vertexArrow E).hom) ≫
      (vertexSection a).section_ :=
  Arrow.AugmentedCechNerve.ExtraDegeneracy.s_comp_π_0 _ _ n

lemma vertexExtraDegeneracy_succ {E : Type u} (a : E) (n : ℕ) (i : Fin (n+1)) :
    (vertexExtraDegeneracy a).s n ≫ WidePullback.π _ i.succ =
      WidePullback.π (B := (vertexArrow E).right)
        (objs := fun _ : Fin (n+1) => E) (arrows := fun _ => (vertexArrow E).hom) i :=
  Arrow.AugmentedCechNerve.ExtraDegeneracy.s_comp_π_succ _ _ n i
end CodexAIGC.MixedHodge.AffineVertexChains
