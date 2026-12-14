import CodexAIGCLogarithmicZeroNormalDeterminant
import CodexAIGCKoszulBranchPhiNormalization

noncomputable section
set_option autoImplicit false
open TopologicalSpace

namespace CodexAIGC.KoszulDiagonalNormalValue

open MixedHodge.PetersSteenbrink.Ch04 KoszulBranchDlogNormalization
  KoszulBranchPhiNormalization LogarithmicZeroNormalDeterminant
  AlternatingCoordinateExpansion LogarithmicFactorDerivative

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  {x : X.space} (c : AdaptedChart D.component x)
  (W : Opens X.space) (hW : (W : Set X.space) ⊆ c.chart.val.source)

/-- The actual branch Phi value spans the specified constant normal wedge,
with the period factor fixed by the original comparison. The same list of
branch coordinates is used on both sides. -/
theorem normal_value (p m : ℕ) (b : Fin m → Fin c.branches) (k : Form X.dimension 0)
    (z : Coordinates X)
    (hz : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart) :
    cast (congrArg (Form X.dimension) (Nat.zero_add m))
        (append (fun _ => k) m (fun i => Fin.castLE c.branches_le (b i)) z) =
      ((MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ)) * scalar k) •
        (koszulPhiValue D p m W (fun _ => 1)
          (fun i => branchClass D c W hW (b i))).val.val c.chart z := by
  rw [append_eq]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.smul_apply, CoordinateDeterminantWedge.weighted_apply,
    ContinuousAlternatingMap.smul_apply, value_branch_chart D c W hW p m b z hz]
  have ht : MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ) ≠ 0 :=
    zpow_ne_zero _ MixedHodge.TateComplexLattice.periodBase_ne_zero
  change scalar k * _ = (MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ) * scalar k) *
    ((MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ))⁻¹ * _)
  have hmul (s d : ℂ) :
      (MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ) * s) *
        ((MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ))⁻¹ * d) = s * d := by
    calc
      _ = (MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ) *
          (MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ))⁻¹) * (s*d) := by ring
      _ = s*d := by rw [mul_inv_cancel₀ ht, one_mul]
  exact (hmul (scalar k) _).symm

end CodexAIGC.KoszulDiagonalNormalValue

#print axioms CodexAIGC.KoszulDiagonalNormalValue.normal_value
