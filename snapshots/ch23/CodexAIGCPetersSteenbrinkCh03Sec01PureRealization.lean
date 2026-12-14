import CodexAIGCPetersSteenbrinkCh03Sec01PureGrothendieck
import CodexAIGCCoefficientHodgeStructure
import CodexAIGCFieldComplexification

/-! Example 3.2(1) with the rational weight-descent issue explicit.
An arbitrary multiweight real Hodge decomposition of an R-module need
not have its weights defined on R tensor Q. The printed implication is
kept as a proposition; the repaired construction uses actual rational
weight subspaces and returns the original module, including torsion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
local notation "L" => CanonicalRationalization.Carrier R

def pureComplexWeight (H : CoefficientHodgeStructure R V) (m : ℤ) :
    Submodule ℂ (ℂ ⊗[R] V) :=
  ⨆ i : ℤ × ℤ, ⨆ (_ : i.1+i.2=m), H.component i

structure RationalWeightDescent (H : CoefficientHodgeStructure R V) where
  grading : ℤ → Submodule L (L ⊗[R] V)
  internal : DirectSum.IsInternal grading
  complexification : ∀ m : ℤ, ((grading m).baseChange ℂ).map
    (coefficientFieldComplexEquiv (R := R) (K := L) (V := V)).toLinearMap = pureComplexWeight H m

def IsPureMixedRealization (H : CoefficientHodgeStructure R V)
    (M : CanonicalRationalization.MixedHodgeStructure R V) : Prop :=
  (∀ p : ℤ, M.hodge.step p = H.hodge.step p) ∧
    ∀ m : ℤ, (M.fieldHodge.weight.fieldComplexify.step m).map
      (coefficientFieldComplexEquiv (R := R) (K := L) (V := V)).toLinearMap =
        ⨆ n : {n : ℤ // n ≤ m}, pureComplexWeight H n

def printed_3_2_1_statement (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (V : Type)
    [AddCommGroup V] [Module R V] [Module.Finite R V] : Prop :=
  ∀ H : CoefficientHodgeStructure R V,
    ∃ M : CanonicalRationalization.MixedHodgeStructure R V, IsPureMixedRealization H M

theorem example_3_2_rationallySplit (H : CoefficientHodgeStructure R V)
    (D : RationalWeightDescent H) :
    ∃ M : CanonicalRationalization.MixedHodgeStructure R V,
      IsPureMixedRealization H M ∧
        ∀ m : ℤ, M.weight.step m = ⨆ n : {n : ℤ // n ≤ m}, D.grading n := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
