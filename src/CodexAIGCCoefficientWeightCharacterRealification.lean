import CodexAIGCCoefficientWeightCharacterComodule

/-! A pure coefficient Hodge structure has the canonical weight
character defined on its original coefficient module; its realified
character agrees with the diagonal action of the actual real S comodule.
The whole S representation is not asserted to descend to R. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge
open ComplexDeligneTorus
namespace RealHodgeStructure
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem complexWeight_eq_top_of_isWeight (H : RealHodgeStructure W) (k : ℤ)
    (hk : H.IsWeight k) : H.complexWeight k = ⊤ := by
  apply top_unique
  rw [←H.internal.submodule_iSup_eq_top]
  apply iSup_le
  intro i
  by_cases hi : i.1+i.2=k
  · exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  · rw [hk i hi]
    exact bot_le

theorem weightPart_eq_top_of_isWeight (H : RealHodgeStructure W) (k : ℤ)
    (hk : H.IsWeight k) : H.weightPart k = ⊤ := by
  change RealComplexification.realDescent (H.complexWeight k) = ⊤
  rw [H.complexWeight_eq_top_of_isWeight k hk]
  rfl

end RealHodgeStructure

variable {R : Type u} [CommRing R] [Algebra R ℝ]
  {V : Type v} [AddCommGroup V] [Module R V] [Module.Finite R V]

namespace CoefficientHodgeStructure
variable (H : CoefficientHodgeStructure R V)

def originalWeightComodule (k : ℤ) : CoefficientMultiplicativeComodule R V :=
  coefficientWeightCharacterComodule R V k

theorem realification_diagonal_is_originalWeightCharacter
    (k : ℤ) (hk : H.IsWeight k) (r : ℝˣ)
    (x : CoefficientRealification.Carrier R V) :
    H.realificationComodule.realPointAction (realScalarPoint r) x =
      coefficientWeightPointCharacter ℝ (CoefficientRealification.Carrier R V) k r x := by
  have hx : x ∈ H.realHodge.weightPart k := by
    rw [H.realHodge.weightPart_eq_top_of_isWeight k hk]
    trivial
  have h := (H.realificationComodule_weight_iff k x).mp hx r
  change H.realificationComodule.realPointAction (realScalarPoint r) x =
    ((r^(-k) : ℝˣ) : ℝ) • x
  simpa only [Units.val_zpow_eq_zpow_val] using h

end CoefficientHodgeStructure
end CodexAIGC.MixedHodge
