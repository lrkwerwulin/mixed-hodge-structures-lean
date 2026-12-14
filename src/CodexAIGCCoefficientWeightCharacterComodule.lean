import CodexAIGCCoefficientTorusRealificationClassification
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! The weight character of Gm is defined on the original coefficient
module, including torsion, over every commutative coefficient ring. This
constructs the weight-action descent required by the literal adjacent
Lemma 2.7, and makes no assertion that the whole S action descends to R. -/
noncomputable section
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge
variable (R : Type u) [CommRing R]
  (V : Type v) [AddCommGroup V] [Module R V]

abbrev CoefficientMultiplicativeCoordinates := AddMonoidAlgebra R ℤ

structure CoefficientMultiplicativeComodule where
  coaction : V →ₗ[R] CoefficientMultiplicativeCoordinates R ⊗[R] V
  coassoc : (TensorProduct.assoc R (CoefficientMultiplicativeCoordinates R)
    (CoefficientMultiplicativeCoordinates R) V).toLinearMap.comp
      (((Coalgebra.comul (R := R) (A := CoefficientMultiplicativeCoordinates R)).rTensor V).comp
        coaction) =
    (coaction.lTensor (CoefficientMultiplicativeCoordinates R)).comp coaction
  counit : (TensorProduct.lid R V).toLinearMap.comp
    (((Coalgebra.counit (R := R) (A := CoefficientMultiplicativeCoordinates R)).rTensor V).comp
      coaction) = LinearMap.id

def coefficientWeightCharacter (k : ℤ) : CoefficientMultiplicativeCoordinates R :=
  Finsupp.single (-k) 1

theorem coefficientWeightCharacter_comul (k : ℤ) :
    Coalgebra.comul (R := R) (coefficientWeightCharacter R k) =
      coefficientWeightCharacter R k ⊗ₜ[R] coefficientWeightCharacter R k := by
  simp [coefficientWeightCharacter]

theorem coefficientWeightCharacter_counit (k : ℤ) :
    Coalgebra.counit (R := R) (coefficientWeightCharacter R k) = 1 := by
  simp [coefficientWeightCharacter]

def coefficientWeightCharacterComodule (k : ℤ) : CoefficientMultiplicativeComodule R V where
  coaction := TensorProduct.mk R (CoefficientMultiplicativeCoordinates R) V
    (coefficientWeightCharacter R k)
  coassoc := by
    apply LinearMap.ext
    intro v
    change TensorProduct.assoc R (CoefficientMultiplicativeCoordinates R)
      (CoefficientMultiplicativeCoordinates R) V
        (Coalgebra.comul (R := R) (coefficientWeightCharacter R k) ⊗ₜ[R] v) =
      coefficientWeightCharacter R k ⊗ₜ[R] (coefficientWeightCharacter R k ⊗ₜ[R] v)
    rw [coefficientWeightCharacter_comul,TensorProduct.assoc_tmul]
  counit := by
    apply LinearMap.ext
    intro v
    change TensorProduct.lid R V
      (Coalgebra.counit (R := R) (coefficientWeightCharacter R k) ⊗ₜ[R] v) = v
    rw [coefficientWeightCharacter_counit,TensorProduct.lid_tmul,one_smul]

def coefficientWeightPointCharacter (k : ℤ) : Rˣ →* (V ≃ₗ[R] V) where
  toFun r := LinearEquiv.smulOfUnit (r ^ (-k))
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    intro v
    change ((1 : Rˣ)^(-k)) • v = v
    simp
  map_mul' r s := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    intro v
    change ((r*s)^(-k)) • v = (r^(-k)) • ((s^(-k)) • v)
    rw [mul_zpow,mul_smul]

theorem coefficientWeightPointCharacter_apply (k : ℤ) (r : Rˣ) (v : V) :
    coefficientWeightPointCharacter R V k r v = (r ^ (-k) : Rˣ) • v := rfl

end CodexAIGC.MixedHodge
