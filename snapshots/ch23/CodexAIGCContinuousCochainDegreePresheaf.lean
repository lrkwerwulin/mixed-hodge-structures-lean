import CodexAIGCContinuousSingularCochainPresheaf
import Mathlib.Topology.Sheaves.Presheaf

/-! Degree evaluation of the continuous cochain presheaf. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

def continuousCochainDegreePresheaf (n : ℕ) : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M) :=
  continuousOpenCochainPresheaf R M ⋙ HomologicalComplex.eval _ _ n

def continuousCochainPresheafDifferential (n : ℕ) :
    continuousCochainDegreePresheaf R (M := M) n ⟶
      continuousCochainDegreePresheaf R (M := M) (n+1) where
  app U := ((continuousOpenCochainPresheaf R M).obj U).d n (n+1)
  naturality _ _ f := ((continuousOpenCochainPresheaf R M).map f).comm n (n+1)

end CodexAIGC.MixedHodge.ContinuousSingular
