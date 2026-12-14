import CodexAIGCTateComplexLattice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.NormalCircleCovering

open CodexAIGC.MixedHodge

/-- The unit-period covering, with the same positive loop as in the
chapter's Tate lattice. -/
def cover (t : ℝ) : Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (t : AddCircle (1 : ℝ))

theorem isCoveringMap : IsCoveringMap cover :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).homeomorph_comp
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)

theorem positive_loop (t : ℝ) :
    (cover t : ℂ) = Complex.exp (TateComplexLattice.periodBase * (t : ℂ)) := by
  unfold cover
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  congr 1
  unfold TateComplexLattice.periodBase
  push_cast
  ring

#print axioms isCoveringMap
#print axioms positive_loop

end CodexAIGC.NormalCircleCovering

