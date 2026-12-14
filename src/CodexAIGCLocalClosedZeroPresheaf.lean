import CodexAIGCLocalClosedZeroRestriction
import Mathlib.Topology.Sheaves.Presheaf

/-! Native presheaves of actual closed zero forms and locally constant
real functions, with their genuine restriction-compatible isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedZeroPresheaf : TopCat.Presheaf (ModuleCat.{u} ℝ) (TopCat.of E) where
  obj U := ModuleCat.of ℝ (LinearMap.ker (exteriorDerivativeOn U.unop.isOpen.uniqueDiffOn 0))
  map {U V} f := ModuleCat.ofHom
    (closedZeroRestriction V.unop.isOpen U.unop.isOpen f.unop.le)
  map_id U := by
    apply ModuleCat.hom_ext
    exact closedZeroRestriction_id U.unop.isOpen
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext
    exact (closedZeroRestriction_comp W.unop.isOpen V.unop.isOpen U.unop.isOpen
      g.unop.le f.unop.le).symm

omit [NormedSpace ℝ E] in
def locallyConstantRealPresheaf : TopCat.Presheaf (ModuleCat.{u} ℝ) (TopCat.of E) where
  obj U := ModuleCat.of ℝ (LocallyConstant U.unop ℝ)
  map {U V} f := ModuleCat.ofHom (locallyConstantRestriction f.unop.le)
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply LocallyConstant.ext
    intro x
    rfl
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply LocallyConstant.ext
    intro x
    rfl

def closedZeroLocallyConstantPresheafIso :
    closedZeroPresheaf (E := E) ≅ locallyConstantRealPresheaf (E := E) :=
  NatIso.ofComponents
    (fun U => (closedZeroLocallyConstantEquiv U.unop.isOpen).toModuleIso) (by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact closedZeroFormFunction_restriction V.unop.isOpen U.unop.isOpen f.unop.le a)

end CodexAIGC.MixedHodge.LocalDifferentialForms
