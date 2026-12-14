import CodexAIGCPureHodge

/-! Rational Tate reindexing on the underlying rational space, after choosing the Tate basis. -/
noncomputable section

namespace CodexAIGC.MixedHodge.PureHodgeStructure

open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {k : ℤ}

def tateTwist (H : PureHodgeStructure V k) (r : ℤ) : PureHodgeStructure V (k - 2*r) where
  hodge := H.hodge.shift r
  opposed := by
    intro p
    change IsCompl (H.hodge.step (p+r)) (conjSubmodule (H.hodge.step (k-2*r-p+1+r)))
    rw [show k-2*r-p+1+r = k-(p+r)+1 by omega]
    exact H.opposed (p+r)

@[simp] theorem tateTwist_hodge_step (H : PureHodgeStructure V k) (r p : ℤ) :
    (H.tateTwist r).hodge.step p = H.hodge.step (p+r) := rfl

end CodexAIGC.MixedHodge.PureHodgeStructure
