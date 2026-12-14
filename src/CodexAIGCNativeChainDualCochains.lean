import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Dual.Defs

/-! Genuine algebraic dual cochains of a native module chain complex.
The coboundary is precomposition with the actual boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R]

def dualChainCochainComplex (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    CochainComplex (ModuleCat.{0} R) ℕ where
  X i := ModuleCat.of R (Module.Dual R (C.X i))
  d i j := ModuleCat.ofHom (C.d j i).hom.dualMap
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change φ ((C.d j i).hom x) = 0
    rw [C.shape j i hij]
    exact map_zero φ
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change φ ((C.d j i).hom ((C.d k j).hom x)) = 0
    have hz := congrArg (fun f : C.X k ⟶ C.X i => f.hom x) (C.d_comp_d k j i)
    change (C.d j i).hom ((C.d k j).hom x) = 0 at hz
    rw [hz]
    exact map_zero φ

def dualChainMap {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) :
    dualChainCochainComplex D ⟶ dualChainCochainComplex C where
  f i := ModuleCat.ofHom (f.f i).hom.dualMap
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change Module.Dual R (D.X i) at φ
    apply LinearMap.ext
    intro x
    change φ ((f.f i).hom ((C.d j i).hom x)) =
      φ ((D.d j i).hom ((f.f j).hom x))
    exact (congrArg φ (congrArg (fun g : C.X j ⟶ D.X i => g.hom x)
      (f.comm j i))).symm

@[simp] lemma dualChainMap_id (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    dualChainMap (𝟙 C) = 𝟙 (dualChainCochainComplex C) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  rfl

@[simp] lemma dualChainMap_comp {C D E : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : C ⟶ D) (g : D ⟶ E) :
    dualChainMap (f ≫ g) = dualChainMap g ≫ dualChainMap f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  rfl

end CodexAIGC.MixedHodge.NativeSingularCochains
