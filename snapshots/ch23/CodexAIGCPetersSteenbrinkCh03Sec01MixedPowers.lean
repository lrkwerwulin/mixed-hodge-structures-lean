import CodexAIGCFieldTensorPowers
import CodexAIGCFieldExteriorPowerAlgebra
import CodexAIGCDeligneTorusRealHodgeClassification
import CodexAIGCCanonicalMixedLiteralTate
import CodexAIGCRationalizedMixedTensor
import CodexAIGCRationalizedMixedHom

/-! Example 3.2 on actual real torus representations and powers of
mixed Hodge structures. The quotient filtrations use the actual
tensor-to-symmetric and tensor-to-exterior maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01

open scoped TensorProduct DirectSum

section RealSplit

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def IsRealSplit (A : FieldMixedHodgeStructure ℝ V) : Prop :=
  ∃ D : RealHodgeStructure V, D.hodge = A.hodge ∧
    ∀ n : ℤ, A.weight.step n = ⨆ k : {k : ℤ // k ≤ n}, D.weightPart k

/-- In Example 3.2(1) the real Deligne torus acts on the original
real space, with the two filtrations induced by its actual weights. -/
theorem example_3_2_realSplit (A : FieldMixedHodgeStructure ℝ V) :
    IsRealSplit A ↔ ∃ C : ComplexDeligneTorus.RealComodule V,
      C.toRealHodgeStructure.hodge = A.hodge ∧
        ∀ n : ℤ, A.weight.step n = ⨆ k : {k : ℤ // k ≤ n}, C.weightPart k := by
  sorry

end RealSplit

section Powers

variable {K : Type} {V : Type*} [Field K] [CharZero K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def tensorPowerWeight (A : FieldMixedHodgeStructure K V) (n : ℕ) (m : ℤ) :
    Submodule K (TensorPower K n V) :=
  Submodule.span K {x | ∃ (a : Fin n → ℤ) (v : Fin n → V),
    (∑ i, a i) ≤ m ∧ (∀ i, v i ∈ A.weight.step (a i)) ∧ x = PiTensorProduct.tprod K v}

def tensorPowerHodgeStep (A : FieldMixedHodgeStructure K V) (n : ℕ) (p : ℤ) :
    Submodule ℂ (ℂ ⊗[K] TensorPower K n V) :=
  (Submodule.span ℂ {x | ∃ (a : Fin n → ℤ) (v : Fin n → ℂ ⊗[K] V),
    p ≤ (∑ i, a i) ∧ (∀ i, v i ∈ A.hodge.step (a i)) ∧ x = PiTensorProduct.tprod ℂ v}).comap
    (FieldTensorPowers.complexEquiv n).toLinearMap

theorem exists_mixedTensorPower (A : FieldMixedHodgeStructure K V) (n : ℕ) :
    ∃ P : FieldMixedHodgeStructure K (TensorPower K n V),
      (∀ m : ℤ, P.weight.step m = tensorPowerWeight A n m) ∧
      (∀ p : ℤ, P.hodge.step p = tensorPowerHodgeStep A n p) := by
  sorry

def mixedTensorPower (A : FieldMixedHodgeStructure K V) (n : ℕ) :=
  Classical.choose (exists_mixedTensorPower A n)

theorem exists_mixedSymmetricPower (A : FieldMixedHodgeStructure K V) (n : ℕ) :
    ∃ P : FieldMixedHodgeStructure K (SymmetricPower K (Fin n) V),
      (∀ m : ℤ, P.weight.step m = (tensorPowerWeight A n m).map (SymmetricPower.mk K (Fin n) V)) ∧
      (∀ p : ℤ, P.hodge.step p = (tensorPowerHodgeStep A n p).map
        ((SymmetricPower.mk K (Fin n) V).baseChange ℂ)) := by
  sorry

theorem exists_mixedExteriorPower (A : FieldMixedHodgeStructure K V) (n : ℕ) :
    ∃ P : FieldMixedHodgeStructure K (⋀[K]^n V),
      (∀ m : ℤ, P.weight.step m = (tensorPowerWeight A n m).map (FieldExteriorPower.mk (K := K) (V := V) n)) ∧
      (∀ p : ℤ, P.hodge.step p = (tensorPowerHodgeStep A n p).map
        ((FieldExteriorPower.mk (K := K) (V := V) n).baseChange ℂ)) := by
  sorry

/-- The multiplication of tensor powers comes from the actual
concatenation map on the direct sum tensor algebra. -/
theorem mixedTensorPower_multiplication (A : FieldMixedHodgeStructure K V) (n m : ℕ) :
    ∃ u : FieldMixedHodgeMorphism ((mixedTensorPower A n).tensor (mixedTensorPower A m))
      (mixedTensorPower A (n+m)),
      u.linear = TensorPower.mulEquiv.toLinearMap := by
  sorry

end Powers

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
