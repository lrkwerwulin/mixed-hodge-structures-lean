import Mathlib.Algebra.Category.ModuleCat.AB
import CodexAIGCNativeChainDualHomotopy
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Category.TopCat.Opens

/-! Native continuous singular cochains with arbitrary commutative-ring
coefficients form an actual contravariant functor and an open-set presheaf.
This does not assert the presheaf is a sheaf or assume a resolution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable (R : Type) [CommRing R]

abbrev continuousChainFunctor : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)

def continuousCochainFunctor : TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ where
  obj X := dualChainCochainComplex ((continuousChainFunctor R).obj (unop X))
  map f := dualChainMap ((continuousChainFunctor R).map f.unop)
  map_id X := by
    change dualChainMap ((continuousChainFunctor R).map (𝟙 (unop X))) = _
    rw [(continuousChainFunctor R).map_id,dualChainMap_id]
  map_comp f g := by
    change dualChainMap ((continuousChainFunctor R).map (g.unop ≫ f.unop)) = _
    rw [(continuousChainFunctor R).map_comp,dualChainMap_comp]

def continuousOpenCochainPresheaf (M : Type) [TopologicalSpace M] :
    (Opens M)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  (Opens.toTopCat (TopCat.of M)).op ⋙ continuousCochainFunctor R

/-- A genuine topological homotopy induces a genuine cochain homotopy. -/
def continuousCochainHomotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) :
    Homotopy ((continuousCochainFunctor R).map f.op)
      ((continuousCochainFunctor R).map g.op) :=
  dualChainHomotopy (R := R) (H.singularChainComplexFunctorObjMap (ModuleCat.of R R))
end CodexAIGC.MixedHodge.ContinuousSingular


