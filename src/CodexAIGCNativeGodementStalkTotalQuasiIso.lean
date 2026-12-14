import CodexAIGCNativeGodementStalkTotalHomotopy
import Mathlib.Algebra.Homology.QuasiIso

/-! Actual: the constructed signed total contraction gives an
actual homotopy equivalence and hence a quasi-isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def stalkTotalAugmentationHomotopyEquiv (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    HomotopyEquiv ((stalkIntegerSingleBicomplex R X x K).total (.up ℤ))
      ((stalkIntegerBicomplex R X x K).total (.up ℤ)) where
  hom := stalkTotalAugmentation R X x K
  inv := stalkTotalRetraction R X x K
  homotopyHomInvId := Homotopy.ofEq (stalkTotalAugmentation_retraction R X x K)
  homotopyInvHomId := (signedStalkTotalContraction R X x K).symm

instance stalkTotalAugmentation_quasiIso (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    QuasiIso (stalkTotalAugmentation R X x K) := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (stalkTotalAugmentationHomotopyEquiv R X x K).toHomologyIso n |>.isIso_hom

end CodexAIGC.MixedHodge.NativeGodement

