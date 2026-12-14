import CodexAIGCTensorWeightLayers
import Mathlib.LinearAlgebra.TensorProduct.Quotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open scoped TensorProduct DirectSum
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

theorem tensorSubspace_le_convolution (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (a b m : ℤ) (hab : a+b≤m) : tensorSubspace (W.step a) (Z.step b) ≤
      (W.tensorConvolution Z).step m :=
  (tensorSubspace_mono le_rfl (Z.monotone (by omega))).trans
    (le_iSup (fun i : ℤ => tensorSubspace (W.step i) (Z.step (m-i))) a)

def tensorStepInclusion (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (a b m : ℤ) (hab : a+b≤m) : W.step a ⊗[K] Z.step b →ₗ[K] (W.tensorConvolution Z).step m :=
  (TensorProduct.mapIncl (W.step a) (Z.step b)).codRestrict _
    (fun x => tensorSubspace_le_convolution W Z a b m hab ⟨x,rfl⟩)

def tensorStepClass (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (a b m : ℤ) (hab : a+b≤m) : W.step a ⊗[K] Z.step b →ₗ[K] (W.tensorConvolution Z).Graded m :=
  ((W.tensorConvolution Z).gradedDenominator m).mkQ.comp (tensorStepInclusion W Z a b m hab)

def tensorStepKernel (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U) (a b : ℤ) :
    Submodule K (W.step a ⊗[K] Z.step b) :=
  LinearMap.range (TensorProduct.map (W.gradedDenominator a).subtype LinearMap.id) ⊔
    LinearMap.range (TensorProduct.map LinearMap.id (Z.gradedDenominator b).subtype)

theorem tensorStepKernel_le_ker (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (a b m : ℤ) (hab : a+b=m) :
    tensorStepKernel W Z a b ≤ LinearMap.ker (tensorStepClass W Z a b m (by omega)) := by
  apply sup_le
  · rintro z ⟨t,rfl⟩
    change tensorStepClass W Z a b m _ (TensorProduct.map (W.gradedDenominator a).subtype LinearMap.id t)=0
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change x.val.val ⊗ₜ[K] y.val ∈ (W.tensorConvolution Z).step (m-1)
      apply tensorSubspace_le_convolution W Z (a-1) b (m-1) (by omega)
      exact ⟨(⟨x.val.val,x.property⟩ : W.step (a-1)) ⊗ₜ[K] y,rfl⟩
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  · rintro z ⟨t,rfl⟩
    change tensorStepClass W Z a b m _ (TensorProduct.map LinearMap.id (Z.gradedDenominator b).subtype t)=0
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change x.val ⊗ₜ[K] y.val.val ∈ (W.tensorConvolution Z).step (m-1)
      apply tensorSubspace_le_convolution W Z a (b-1) (m-1) (by omega)
      exact ⟨x ⊗ₜ[K] (⟨y.val.val,y.property⟩ : Z.step (b-1)),rfl⟩
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]

def tensorPairGradedMap (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (a b m : ℤ) (hab : a+b=m) : W.Graded a ⊗[K] Z.Graded b →ₗ[K] (W.tensorConvolution Z).Graded m :=
  ((tensorStepKernel W Z a b).liftQ (tensorStepClass W Z a b m (by omega))
    (tensorStepKernel_le_ker W Z a b m hab)).comp
      (TensorProduct.quotientTensorQuotientEquiv (W.gradedDenominator a) (Z.gradedDenominator b)).toLinearMap

theorem tensorPairGradedMap_class (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (a b m : ℤ) (hab : a+b=m) (x : W.step a) (y : Z.step b) :
    tensorPairGradedMap W Z a b m hab
      ((W.gradedDenominator a).mkQ x ⊗ₜ[K] (Z.gradedDenominator b).mkQ y)=
        tensorStepClass W Z a b m (by omega) (x ⊗ₜ[K] y) := by
  change ((tensorStepKernel W Z a b).liftQ (tensorStepClass W Z a b m (by omega))
    (tensorStepKernel_le_ker W Z a b m hab))
    (TensorProduct.quotientTensorQuotientEquiv (W.gradedDenominator a) (Z.gradedDenominator b)
      (Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y)) = _
  rw [TensorProduct.quotientTensorQuotientEquiv_apply_tmul_mk_tmul_mk]
  rfl
end CodexAIGC.MixedHodge
