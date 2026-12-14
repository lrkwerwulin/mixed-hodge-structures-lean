import CodexAIGCSymmetricHodgeAlgebra
import CodexAIGCMixedTensorAssociator
import CodexAIGCPureToMixed

/-! Actual homogeneous multiplication on `T(V) ⊗ T(U)`, in particular `U = V∨`.
Only finite-dimensional rational homogeneous pieces are considered. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open Complexification

namespace PureHodgeMorphism
section TensorMap
variable {V V' U U' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup U'] [Module ℚ U'] [FiniteDimensional ℚ U'] {k l : ℤ}
  {H : PureHodgeStructure V k} {H' : PureHodgeStructure V' k}
  {G : PureHodgeStructure U l} {G' : PureHodgeStructure U' l}

/-- Actual tensor product of pure Hodge morphisms. -/
def algebraTensorMap (f : PureHodgeMorphism H H') (g : PureHodgeMorphism G G') :
    PureHodgeMorphism (H.tensor G) (H'.tensor G') where
  linear := TensorProduct.map f.linear g.linear
  preserves := by
    intro p
    have hm := (f.toMixed.tensor g.toMixed).hodge_preserves p
    simpa only [PureHodgeStructure.tensor_hodge_step,MixedHodgeStructure.tensor_hodge_step,
      Submodule.map_iSup,PureHodgeStructure.toMixed,PureHodgeMorphism.toMixed,
      MixedHodgeMorphism.tensor_linear] using hm
end TensorMap
end PureHodgeMorphism

section Shuffle
variable {V U T S : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
  [AddCommGroup S] [Module ℚ S] [FiniteDimensional ℚ S]
  {k l a b : ℤ}

private def mixedAlgebraShuffle (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (J : MixedHodgeStructure T) (K : MixedHodgeStructure S) :
    MixedHodgeMorphism ((H.tensor G).tensor (J.tensor K)) ((H.tensor J).tensor (G.tensor K)) :=
  (MixedHodgeMorphism.tensorAssocInv H J (G.tensor K)).comp
    (((MixedHodgeMorphism.id H).tensor (MixedHodgeMorphism.tensorAssoc J G K)).comp
      (((MixedHodgeMorphism.id H).tensor
        ((MixedHodgeMorphism.tensorComm G J).tensor (MixedHodgeMorphism.id K))).comp
        (((MixedHodgeMorphism.id H).tensor (MixedHodgeMorphism.tensorAssocInv G J K)).comp
          (MixedHodgeMorphism.tensorAssoc H G (J.tensor K)))))

private theorem mixedAlgebraShuffle_linear (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (J : MixedHodgeStructure T) (K : MixedHodgeStructure S) :
    (mixedAlgebraShuffle H G J K).linear =
      (TensorProduct.tensorTensorTensorComm ℚ V U T S).toLinearMap := by
  ext v u t s
  rfl

/-- The genuine four-factor interchange preserves Hodge convolution. -/
theorem algebraTensorShuffle_preserves (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (J : PureHodgeStructure T a) (K : PureHodgeStructure S b) (p : ℤ) :
    (((H.tensor G).tensor (J.tensor K)).hodge.step p).map
      ((TensorProduct.tensorTensorTensorComm ℚ V U T S).toLinearMap.baseChange ℂ) ≤
      ((H.tensor J).tensor (G.tensor K)).hodge.step p := by
  have hm := (mixedAlgebraShuffle H.toMixed G.toMixed J.toMixed K.toMixed).hodge_preserves p
  rw [mixedAlgebraShuffle_linear] at hm
  simpa only [PureHodgeStructure.tensor_hodge_step,MixedHodgeStructure.tensor_hodge_step,
    Submodule.map_iSup,PureHodgeStructure.toMixed] using hm
end Shuffle

private theorem algebraTensorTop {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] :
    tensorSubspace (⊤ : Submodule ℂ M) (⊤ : Submodule ℂ N) = ⊤ := by
  apply top_unique
  intro x _
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b => exact ⟨(⟨a,trivial⟩ ⊗ₜ[ℂ] ⟨b,trivial⟩),rfl⟩
  | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)

/-- The genuine scalar unit of the tensor product of the two degree-zero algebras. -/
def rationalTensorAlgebraUnit : PureHodgeMorphism (rationalTate 0)
    (((rationalTate 0).tensor (rationalTate 0)).reweight (by norm_num)) where
  linear := TensorProduct.mk ℚ ℚ ℚ 1
  preserves := by
    intro p
    rw [PureHodgeStructure.reweight_hodge_step]
    by_cases hp : p ≤ 0
    · have ht : ((rationalTate 0).tensor (rationalTate 0)).hodge.step p = ⊤ := by
        apply top_unique
        rw [PureHodgeStructure.tensor_hodge_step]
        apply le_iSup_of_le (0:ℤ)
        simp only [rationalTate_hodge_step,neg_zero,le_refl,if_true,sub_zero,hp,
          algebraTensorTop,Submodule.map_top]
        exact le_of_eq (LinearMap.range_eq_top_of_surjective _ tensorComplexificationEquiv.symm.surjective).symm
      rw [ht]
      exact le_top
    · simp only [rationalTate_hodge_step,neg_zero,hp,if_false,Submodule.map_bot,bot_le]

namespace PureHodgeStructure
variable {V U : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] {k l : ℤ}

/-- Actual homogeneous multiplication on two tensor algebras, using the canonical middle-factor interchange. -/
def tensorPowerPairMultiplication (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (n m a b : ℕ) :
    PureHodgeMorphism (((H.tensorPower n).tensor (G.tensorPower m)).tensor
      ((H.tensorPower a).tensor (G.tensorPower b)))
      (((H.tensorPower (n+a)).tensor (G.tensorPower (m+b))).reweight (by push_cast; ring)) where
  linear := (TensorProduct.map (H.tensorPowerMultiplication n a).linear
    (G.tensorPowerMultiplication m b).linear).comp
      (TensorProduct.tensorTensorTensorComm ℚ (TensorPower ℚ n V) (TensorPower ℚ m U)
        (TensorPower ℚ a V) (TensorPower ℚ b U)).toLinearMap
  preserves := by
    intro p
    rw [LinearMap.baseChange_comp,Submodule.map_comp,reweight_hodge_step]
    apply le_trans (Submodule.map_mono
      (algebraTensorShuffle_preserves (H.tensorPower n) (G.tensorPower m)
        (H.tensorPower a) (G.tensorPower b) p))
    have hm := ((H.tensorPowerMultiplication n a).algebraTensorMap
      (G.tensorPowerMultiplication m b)).preserves p
    simpa only [tensor_hodge_step,reweight_hodge_step,PureHodgeMorphism.algebraTensorMap] using hm


/-- The actual product unit on `T(V) ⊗ T(U)` is pure. -/
def tensorPowerPairUnit (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) :
    PureHodgeMorphism (rationalTate 0)
      (((H.tensorPower 0).tensor (G.tensorPower 0)).reweight (by simp)) where
  linear := (TensorProduct.map H.tensorPowerUnit.linear G.tensorPowerUnit.linear).comp
    rationalTensorAlgebraUnit.linear
  preserves := by
    intro p
    rw [LinearMap.baseChange_comp,Submodule.map_comp,reweight_hodge_step]
    apply le_trans (Submodule.map_mono (rationalTensorAlgebraUnit.preserves p))
    have hm := (H.tensorPowerUnit.algebraTensorMap G.tensorPowerUnit).preserves p
    simpa only [tensor_hodge_step,reweight_hodge_step,PureHodgeMorphism.algebraTensorMap] using hm

/-- On pure rational tensor generators the homogeneous product is exactly block concatenation. -/
theorem tensorPowerPairMultiplication_tprod (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (n m a b : ℕ) (f : Fin n → V) (g : Fin m → U) (x : Fin a → V) (y : Fin b → U) :
    (H.tensorPowerPairMultiplication G n m a b).linear
      (((PiTensorProduct.tprod ℚ f) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ g) ⊗ₜ[ℚ]
        ((PiTensorProduct.tprod ℚ x) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ y)) =
      (PiTensorProduct.tprod ℚ (Fin.append f x)) ⊗ₜ[ℚ]
        PiTensorProduct.tprod ℚ (Fin.append g y) := by
  simp only [tensorPowerPairMultiplication,LinearMap.comp_apply,LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorComm_tmul,TensorProduct.map_tmul,tensorPowerMultiplication,
    ← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
/-- In particular, multiplication on `T(V) ⊗ T(V∨)` is an actual pure morphism. -/
def tensorDualPowerMultiplication (H : PureHodgeStructure V k) (n m a b : ℕ) :=
  H.tensorPowerPairMultiplication H.dual n m a b
end PureHodgeStructure
end CodexAIGC.MixedHodge