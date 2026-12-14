import CodexAIGCSl2StringEquivalence
import CodexAIGCSl2PolynomialPrimitiveGenerator

/-! Primitive strings are genuinely isomorphic to the book's homogeneous
two-variable polynomial representations, with the actual differential action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

def bookPolynomialStringEquiv (m : ℕ) :
    ((PolynomialModel.generatorPrimitive m).bookStringSubmodule m rfl) ≃ₗ⁅ℝ,RealSl2⁆
      PolynomialModel.Homogeneous m :=
  { LinearEquiv.ofTop
      ((PolynomialModel.generatorPrimitive m).bookStringSubmodule m rfl).toSubmodule
      (PolynomialModel.generator_stringSpace_eq_top m) with
    map_lie' := rfl }

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]
namespace PrimitiveWeightVector

def bookStringPolynomialEquiv {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ) (m : ℕ) (hm : μ=-(m:ℝ)) :
    P.bookStringSubmodule m hm ≃ₗ⁅ℝ,RealSl2⁆ PolynomialModel.Homogeneous m :=
  (P.bookStringLieEquiv (PolynomialModel.generatorPrimitive m) m hm rfl).trans
    (bookPolynomialStringEquiv m)

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz
