import CodexAIGCSl2PolynomialMultiplicityDecomposition
import CodexAIGCSl2PolynomialPrimitiveIntertwiner
import Mathlib.Algebra.Lie.DirectSum

/-! The polynomial tensor multiplicity decomposition intertwines the actual Lie action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open scoped TensorProduct DirectSum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

local instance (m : ℕ) : AddCommGroup (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (AddCommGroup (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))
local instance (m : ℕ) : Module ℝ (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (Module ℝ (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))
local instance (m : ℕ) : LieRingModule RealSl2 (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (LieRingModule RealSl2 (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))
local instance (m : ℕ) : LieModule ℝ RealSl2 (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (LieModule ℝ RealSl2 (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))

def polynomialMultiplicityMap (m : ℕ) : polynomialMultiplicity (V := V) m →ₗ[ℝ] V :=
  (bookPolynomialMultiplicityDecompositionEquiv (V := V)).toLinearMap.comp
    (DirectSum.lof ℝ ℕ (polynomialMultiplicity (V := V)) m)

theorem polynomialMultiplicityMap_lie_tmul (m : ℕ) (X : RealSl2)
    (p : PolynomialModel.Homogeneous m)
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    polynomialMultiplicityMap (V := V) m (⁅X,p⁆ ⊗ₜ[ℝ] v) =
      ⁅X, polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)⁆ := by
  let a := TrivialMultiplicity.linearEquiv (bookPrimitiveWeightSpace (V := V) m) v
  by_cases ha : a.val=0
  · have hv : v=0 := (TrivialMultiplicity.linearEquiv _).injective (Subtype.ext ha)
    simp only [hv,TensorProduct.tmul_zero,map_zero,lie_zero]
  · let P := bookPrimitiveVector ha a.property.1
      (Module.End.mem_eigenspace_iff.mp a.property.2)
    let f : PolynomialModel.Homogeneous m →ₗ[ℝ] V :=
      (polynomialMultiplicityMap (V := V) m).comp
        ((TensorProduct.mk ℝ (PolynomialModel.Homogeneous m)
          (TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m))).flip v)
    have hf : f=(P.polynomialPrimitiveIntertwiner m rfl).toLinearMap := by
      apply (PolynomialModel.primitiveBasis m).ext
      intro j
      change bookPolynomialMultiplicityDecompositionEquiv (V := V)
        (DirectSum.lof ℝ ℕ (polynomialMultiplicity (V := V)) m
          (PolynomialModel.primitiveBasis m j ⊗ₜ[ℝ] v)) = _
      rw [bookPolynomialMultiplicityDecompositionEquiv_basis_tmul]
      exact (P.polynomialPrimitiveIntertwiner_basis m rfl j).symm
    change f ⁅X,p⁆=⁅X,f p⁆
    rw [hf]
    exact (P.polynomialPrimitiveIntertwiner m rfl).map_lie X p

theorem polynomialMultiplicityMap_lie (m : ℕ) (X : RealSl2)
    (z : polynomialMultiplicity (V := V) m) :
    polynomialMultiplicityMap (V := V) m ⁅X,z⁆ =
      ⁅X, polynomialMultiplicityMap (V := V) m z⁆ := by
  induction z using TensorProduct.induction_on with
  | zero =>
      change polynomialMultiplicityMap (V := V) m
        ((LieModule.toEnd ℝ RealSl2 (polynomialMultiplicity (V := V) m) X) 0) = _
      rw [map_zero,map_zero,lie_zero]
  | tmul p v =>
      rw [TensorProduct.LieModule.lie_tmul_right,TrivialMultiplicity.lie_zero,
        TensorProduct.tmul_zero,add_zero]
      exact polynomialMultiplicityMap_lie_tmul m X p v
  | add x y hx hy =>
      change polynomialMultiplicityMap (V := V) m
        ((LieModule.toEnd ℝ RealSl2 (polynomialMultiplicity (V := V) m) X) (x+y)) = _
      rw [map_add,map_add]
      rw [map_add]
      exact (congrArg₂ (·+·) hx hy).trans (lie_add X _ _).symm

def bookPolynomialMultiplicityLieDecompositionEquiv :
    (⨁ (m : ℕ), polynomialMultiplicity (V := V) m) ≃ₗ⁅ℝ,RealSl2⁆ V :=
  { bookPolynomialMultiplicityDecompositionEquiv (V := V) with
    map_lie' := by
      intro X z
      change (bookPolynomialMultiplicityDecompositionEquiv (V := V)).toLinearMap ⁅X,z⁆ =
        ⁅X,(bookPolynomialMultiplicityDecompositionEquiv (V := V)).toLinearMap z⁆
      induction z using DirectSum.induction_on with
      | zero => simp only [lie_zero,map_zero]
      | of m z =>
          have h := (DirectSum.lieModuleOf ℝ ℕ RealSl2
            (polynomialMultiplicity (V := V)) m).map_lie X z
          change DirectSum.of (polynomialMultiplicity (V := V)) m ⁅X,z⁆ =
            ⁅X,DirectSum.of (polynomialMultiplicity (V := V)) m z⁆ at h
          rw [← h]
          exact polynomialMultiplicityMap_lie m X z
      | add x y hx hy => simp only [lie_add,map_add,hx,hy] }

end CodexAIGC.MixedHodge.Sl2Lefschetz
