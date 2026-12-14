import CodexAIGCIntegerExactCochain
import CodexAIGCRingCochainDirectSum
import CodexAIGCIntegerTensorTerms
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum

def integerSumCochain : CochainComplex (ModuleCat ℤ) ℤ :=
  RingDirectSum.complex (fun _ : ℕ => integerCochain)

/-- Actual degreewise raw tensor by the module Z/2 in degree zero. -/
def integerRawTensorCochain : CochainComplex (ModuleCat ℤ) ℤ :=
  ((MonoidalCategory.tensorRight (ModuleCat.of ℤ (ZMod 2))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj integerSumCochain

def integerSumDegreeEquiv (n : ℕ) : integerSumCochain.X (n : ℤ) ≃ₗ[ℤ]
    ⨁ _ : ℕ, integerCochainNat.X n :=
  (DirectSum.congrAddEquiv (fun _ : ℕ =>
    (integerCochainNat.extendXIso (i := n) (i' := (n : ℤ))
      (ComplexShape.embeddingUpIntGE 0) (by simp [ComplexShape.embeddingUpIntGE])).toLinearEquiv.toAddEquiv)).toIntLinearEquiv
def integerRawTensorDegreeZeroEquiv : integerRawTensorCochain.X 0 ≃ₗ[ℤ] InfiniteTwoTorsion :=
  (TensorProduct.congr (integerSumDegreeEquiv 0) (LinearEquiv.refl ℤ (ZMod 2))).trans
    infiniteInteger_tensor_zmodTwo_equiv

theorem integerSumCochain_minusOne_subsingleton : Subsingleton (integerSumCochain.X (-1)) := by
  letI : Subsingleton (integerCochain.X (-1)) :=
    ModuleCat.subsingleton_of_isZero (integerCochainNat.isZero_extend_X
      (ComplexShape.embeddingUpIntGE 0) (-1) (by intro n; simp only [ComplexShape.embeddingUpIntGE_f]; omega))
  change Subsingleton (⨁ _ : ℕ, integerCochain.X (-1))
  infer_instance

theorem integerRawTensor_minusOne_subsingleton :
    Subsingleton (integerRawTensorCochain.X (-1)) := by
  letI := integerSumCochain_minusOne_subsingleton
  change Subsingleton (integerSumCochain.X (-1) ⊗[ℤ] ZMod 2)
  infer_instance

theorem integerRawTensor_one_subsingleton : Subsingleton (integerRawTensorCochain.X 1) := by
  letI : Subsingleton ((⨁ _ : ℕ, integerCochainNat.X 1) ⊗[ℤ] ZMod 2) := infiniteRational_tensor_zmodTwo_subsingleton
  let E := TensorProduct.congr (integerSumDegreeEquiv 1) (LinearEquiv.refl ℤ (ZMod 2))
  exact E.injective.subsingleton

def integerRawTensorHZeroEquiv : integerRawTensorCochain.homology 0 ≃ₗ[ℤ] InfiniteTwoTorsion := by
  letI : Subsingleton ((integerRawTensorCochain.sc 0).X₁) := by
    dsimp only [sc, shortComplexFunctor, shortComplexFunctor']
    rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)]
    exact integerRawTensor_minusOne_subsingleton
  letI : Subsingleton ((integerRawTensorCochain.sc 0).X₃) := by
    dsimp only [sc, shortComplexFunctor, shortComplexFunctor']
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 by decide)]
    exact integerRawTensor_one_subsingleton
  have hf : (integerRawTensorCochain.sc 0).f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x=0 := Subsingleton.elim _ _
    simp [hx]
  have hg : (integerRawTensorCochain.sc 0).g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  exact ((ShortComplex.HomologyData.ofZeros (integerRawTensorCochain.sc 0) hf hg).left.homologyIso).toLinearEquiv.trans
    integerRawTensorDegreeZeroEquiv

theorem integerRawTensorHZero_not_finite :
    ¬ Module.Finite ℤ (integerRawTensorCochain.homology 0) := by
  intro h
  letI := h
  exact infiniteTwoTorsion_not_finite (Module.Finite.equiv integerRawTensorHZeroEquiv)
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
