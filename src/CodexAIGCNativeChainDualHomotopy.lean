import CodexAIGCNativeChainDualCochains
import Mathlib.Algebra.Homology.Opposite

/-! Actual algebraic dualization carries native chain homotopies to
cochain homotopies. No acyclicity or cohomological conclusion is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex Opposite
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable (R : Type) [CommRing R]

def moduleDualFunctor : (ModuleCat.{0} R)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj X := ModuleCat.of R (Module.Dual R (unop X : ModuleCat.{0} R))
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    rfl

instance moduleDualFunctor_additive : (moduleDualFunctor R).Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change Module.Dual R (unop X : ModuleCat.{0} R) at φ
    apply LinearMap.ext
    intro x
    change φ (f.unop.hom x + g.unop.hom x) = φ (f.unop.hom x) + φ (g.unop.hom x)
    exact map_add φ _ _

variable {R}

def dualChainHomotopy {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    {f g : C ⟶ D} (h : Homotopy f g) : Homotopy (dualChainMap f) (dualChainMap g) :=
  (moduleDualFunctor R).mapHomotopy h.op

lemma dualChainHomotopy_homologyMap_eq {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    {f g : C ⟶ D} (h : Homotopy f g) (n : ℕ) :
    homologyMap (dualChainMap f) n = homologyMap (dualChainMap g) n :=
  (dualChainHomotopy h).homologyMap_eq n

def dualChainHomotopyEquiv {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    (h : HomotopyEquiv C D) :
    HomotopyEquiv (dualChainCochainComplex C) (dualChainCochainComplex D) where
  hom := dualChainMap h.inv
  inv := dualChainMap h.hom
  homotopyHomInvId := by
    simpa only [dualChainMap_comp,dualChainMap_id] using
      dualChainHomotopy h.homotopyHomInvId
  homotopyInvHomId := by
    simpa only [dualChainMap_comp,dualChainMap_id] using
      dualChainHomotopy h.homotopyInvHomId

end CodexAIGC.MixedHodge.NativeSingularCochains
