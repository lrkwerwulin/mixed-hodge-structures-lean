import CodexAIGCDeligneTorusRealWeightCharacterization
import CodexAIGCCoefficientHodgeStructure

/-! Classification on the actual realification of a retained finite
coefficient module. This does not assert that its Hopf coaction descends
to the original coefficient ring: an original-R algebraic representation
is a separate datum, and original-R torsion is retained unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge
open ComplexDeligneTorus
variable {R : Type u} [CommRing R] [Algebra R ℝ]
  {V : Type v} [AddCommGroup V] [Module R V] [Module.Finite R V]

def coefficientRealificationHodgeEquiv :
    RealComodule (CoefficientRealification.Carrier R V) ≃ CoefficientHodgeStructure R V where
  toFun C := ⟨realComoduleRealHodgeEquiv C⟩
  invFun H := realComoduleRealHodgeEquiv.symm H.realHodge
  left_inv C := realComoduleRealHodgeEquiv.symm_apply_apply C
  right_inv H := by
    cases H with
    | mk h =>
      exact congrArg (fun h : RealHodgeStructure (CoefficientRealification.Carrier R V) =>
        (⟨h⟩ : CoefficientHodgeStructure R V))
        ((realComoduleRealHodgeEquiv (V := CoefficientRealification.Carrier R V)).apply_symm_apply h)

namespace CoefficientHodgeStructure
variable (H : CoefficientHodgeStructure R V)

def realificationComodule : RealComodule (CoefficientRealification.Carrier R V) :=
  coefficientRealificationHodgeEquiv.symm H

theorem realificationComodule_realHodge :
    H.realificationComodule.toRealHodgeStructure = H.realHodge :=
  realComoduleRealHodgeEquiv.apply_symm_apply H.realHodge

variable [Algebra R ℂ] [IsScalarTower R ℝ ℂ]

theorem realificationComodule_component (p q : ℤ) (x : ℂ ⊗[R] V) :
    x ∈ H.component (p,q) ↔ ∀ z : Points,
      H.realificationComodule.toRepresentation.pointAction z
        (CoefficientRealification.complexEquiv.symm x) =
      ((z.1 : ℂ)^(-p) * (z.2 : ℂ)^(-q)) •
        CoefficientRealification.complexEquiv.symm x := by
  change CoefficientRealification.complexEquiv.symm x ∈ H.realHodge.component (p,q) ↔ _
  rw [←H.realificationComodule_realHodge]
  exact H.realificationComodule.component_point_eigenspace p q _

omit [Algebra R ℂ] [IsScalarTower R ℝ ℂ] in
theorem realificationComodule_weight_iff (k : ℤ)
    (x : CoefficientRealification.Carrier R V) :
    x ∈ H.realHodge.weightPart k ↔ ∀ r : ℝˣ,
      H.realificationComodule.realPointAction (realScalarPoint r) x = (r : ℝ)^(-k) • x := by
  rw [←H.realificationComodule_realHodge]
  exact H.realificationComodule.weightPart_iff_realScalarAction k x

end CoefficientHodgeStructure
end CodexAIGC.MixedHodge
