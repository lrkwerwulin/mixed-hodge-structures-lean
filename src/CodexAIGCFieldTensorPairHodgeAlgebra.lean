import CodexAIGCFieldSymmetricGradedHodgeAlgebra
import CodexAIGCFieldMixedTensorAssociator
import CodexAIGCFieldPureToMixed

/-! Actual homogeneous multiplication on `T(V) ⊗ T(U)`, in particular `U = V∨`.
Only finite-dimensional homogeneous pieces over real coefficient fields are considered.
Prepared source; compilation is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {R : Type} [Field R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ]

namespace FieldPureHodgeMorphism
section TensorMap
variable {V V' U U' : Type*}
  [AddCommGroup V] [Module R V] [FiniteDimensional R V]
  [AddCommGroup V'] [Module R V'] [FiniteDimensional R V']
  [AddCommGroup U] [Module R U] [FiniteDimensional R U]
  [AddCommGroup U'] [Module R U'] [FiniteDimensional R U'] {k l : ℤ}
  {H : FieldPureHodgeStructure R V k} {H' : FieldPureHodgeStructure R V' k}
  {G : FieldPureHodgeStructure R U l} {G' : FieldPureHodgeStructure R U' l}

/-- Actual tensor product of pure Hodge morphisms. -/
def algebraTensorMap (f : FieldPureHodgeMorphism H H') (g : FieldPureHodgeMorphism G G') :
    FieldPureHodgeMorphism (H.tensor G) (H'.tensor G') where
  linear := TensorProduct.map f.linear g.linear
  preserves := by
    intro p
    have hm := (f.toMixed.tensor g.toMixed).hodge_preserves p
    simpa only [FieldPureHodgeStructure.tensor_hodge_step,FieldMixedHodgeStructure.tensor_hodge_step,
      Submodule.map_iSup,FieldPureHodgeStructure.toMixed,FieldPureHodgeMorphism.toMixed,
      FieldMixedHodgeMorphism.tensor_linear] using hm
end TensorMap
end FieldPureHodgeMorphism

section Shuffle
variable {V U T S : Type*}
  [AddCommGroup V] [Module R V] [FiniteDimensional R V]
  [AddCommGroup U] [Module R U] [FiniteDimensional R U]
  [AddCommGroup T] [Module R T] [FiniteDimensional R T]
  [AddCommGroup S] [Module R S] [FiniteDimensional R S]
  {k l a b : ℤ}

private def fieldMixedAlgebraShuffle (H : FieldMixedHodgeStructure R V) (G : FieldMixedHodgeStructure R U)
    (J : FieldMixedHodgeStructure R T) (K : FieldMixedHodgeStructure R S) :
    FieldMixedHodgeMorphism ((H.tensor G).tensor (J.tensor K)) ((H.tensor J).tensor (G.tensor K)) :=
  (FieldMixedHodgeMorphism.tensorAssocInv H J (G.tensor K)).comp
    (((FieldMixedHodgeMorphism.id H).tensor (FieldMixedHodgeMorphism.tensorAssoc J G K)).comp
      (((FieldMixedHodgeMorphism.id H).tensor
        ((FieldMixedHodgeMorphism.tensorComm G J).tensor (FieldMixedHodgeMorphism.id K))).comp
        (((FieldMixedHodgeMorphism.id H).tensor (FieldMixedHodgeMorphism.tensorAssocInv G J K)).comp
          (FieldMixedHodgeMorphism.tensorAssoc H G (J.tensor K)))))

private theorem fieldMixedAlgebraShuffle_linear (H : FieldMixedHodgeStructure R V) (G : FieldMixedHodgeStructure R U)
    (J : FieldMixedHodgeStructure R T) (K : FieldMixedHodgeStructure R S) :
    (fieldMixedAlgebraShuffle H G J K).linear =
      (TensorProduct.tensorTensorTensorComm R V U T S).toLinearMap := by
  ext v u t s
  rfl

/-- The genuine four-factor interchange preserves Hodge convolution. -/
theorem fieldAlgebraTensorShuffle_preserves (H : FieldPureHodgeStructure R V k) (G : FieldPureHodgeStructure R U l)
    (J : FieldPureHodgeStructure R T a) (K : FieldPureHodgeStructure R S b) (p : ℤ) :
    (((H.tensor G).tensor (J.tensor K)).hodge.step p).map
      ((TensorProduct.tensorTensorTensorComm R V U T S).toLinearMap.baseChange ℂ) ≤
      ((H.tensor J).tensor (G.tensor K)).hodge.step p := by
  have hm := (fieldMixedAlgebraShuffle H.toMixed G.toMixed J.toMixed K.toMixed).hodge_preserves p
  rw [fieldMixedAlgebraShuffle_linear] at hm
  simpa only [FieldPureHodgeStructure.tensor_hodge_step,FieldMixedHodgeStructure.tensor_hodge_step,
    Submodule.map_iSup,FieldPureHodgeStructure.toMixed] using hm
end Shuffle

private theorem fieldAlgebraTensorTop {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] :
    tensorSubspace (⊤ : Submodule ℂ M) (⊤ : Submodule ℂ N) = ⊤ := by
  apply top_unique
  intro x _
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b => exact ⟨(⟨a,trivial⟩ ⊗ₜ[ℂ] ⟨b,trivial⟩),rfl⟩
  | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)

/-- The genuine scalar unit of the tensor product of the two degree-zero algebras. -/
def fieldTensorAlgebraUnit : FieldPureHodgeMorphism (FieldPureHodgeStructure.scalarUnit (K := R))
    (((FieldPureHodgeStructure.scalarUnit (K := R)).tensor (FieldPureHodgeStructure.scalarUnit (K := R))).reweight (by norm_num)) where
  linear := TensorProduct.mk R R R 1
  preserves := by
    intro p
    rw [FieldPureHodgeStructure.reweight_hodge_step]
    by_cases hp : p ≤ 0
    · have ht : ((FieldPureHodgeStructure.scalarUnit (K := R)).tensor (FieldPureHodgeStructure.scalarUnit (K := R))).hodge.step p = ⊤ := by
        apply top_unique
        rw [FieldPureHodgeStructure.tensor_hodge_step]
        apply le_iSup_of_le (0:ℤ)
        simp only [FieldPureHodgeStructure.scalarUnit,DecreasingFiltration.concentrated,le_refl,if_true,sub_zero,hp,
          fieldAlgebraTensorTop,Submodule.map_top]
        exact le_of_eq (LinearMap.range_eq_top_of_surjective _ FieldTensor.tensorComplexificationEquiv.symm.surjective).symm
      rw [ht]
      exact le_top
    · simp only [FieldPureHodgeStructure.scalarUnit,DecreasingFiltration.concentrated,hp,if_false,Submodule.map_bot,bot_le]

namespace FieldPureHodgeStructure
variable {V U : Type*}
  [AddCommGroup V] [Module R V] [FiniteDimensional R V]
  [AddCommGroup U] [Module R U] [FiniteDimensional R U] {k l : ℤ}

/-- Actual homogeneous multiplication on two tensor algebras, using the canonical middle-factor interchange. -/
def tensorPowerPairMultiplication (H : FieldPureHodgeStructure R V k) (G : FieldPureHodgeStructure R U l)
    (n m a b : ℕ) :
    FieldPureHodgeMorphism (((H.tensorPower n).tensor (G.tensorPower m)).tensor
      ((H.tensorPower a).tensor (G.tensorPower b)))
      (((H.tensorPower (n+a)).tensor (G.tensorPower (m+b))).reweight (by push_cast; ring)) where
  linear := (TensorProduct.map (H.tensorPowerMultiplication n a).linear
    (G.tensorPowerMultiplication m b).linear).comp
      (TensorProduct.tensorTensorTensorComm R (TensorPower R n V) (TensorPower R m U)
        (TensorPower R a V) (TensorPower R b U)).toLinearMap
  preserves := by
    intro p
    rw [LinearMap.baseChange_comp,Submodule.map_comp,reweight_hodge_step]
    apply le_trans (Submodule.map_mono
      (fieldAlgebraTensorShuffle_preserves (H.tensorPower n) (G.tensorPower m)
        (H.tensorPower a) (G.tensorPower b) p))
    have hm := ((H.tensorPowerMultiplication n a).algebraTensorMap
      (G.tensorPowerMultiplication m b)).preserves p
    simpa only [tensor_hodge_step,reweight_hodge_step,FieldPureHodgeMorphism.algebraTensorMap] using hm


/-- The actual product unit on `T(V) ⊗ T(U)` is pure. -/
def tensorPowerPairUnit (H : FieldPureHodgeStructure R V k) (G : FieldPureHodgeStructure R U l) :
    FieldPureHodgeMorphism (FieldPureHodgeStructure.scalarUnit (K := R))
      (((H.tensorPower 0).tensor (G.tensorPower 0)).reweight (by simp)) where
  linear := (TensorProduct.map H.tensorPowerUnit.linear G.tensorPowerUnit.linear).comp
    fieldTensorAlgebraUnit.linear
  preserves := by
    intro p
    rw [LinearMap.baseChange_comp,Submodule.map_comp,reweight_hodge_step]
    apply le_trans (Submodule.map_mono (fieldTensorAlgebraUnit.preserves p))
    have hm := (H.tensorPowerUnit.algebraTensorMap G.tensorPowerUnit).preserves p
    simpa only [tensor_hodge_step,reweight_hodge_step,FieldPureHodgeMorphism.algebraTensorMap] using hm

/-- On pure coefficient tensor generators the homogeneous product is exactly block concatenation. -/
theorem tensorPowerPairMultiplication_tprod (H : FieldPureHodgeStructure R V k) (G : FieldPureHodgeStructure R U l)
    (n m a b : ℕ) (f : Fin n → V) (g : Fin m → U) (x : Fin a → V) (y : Fin b → U) :
    (H.tensorPowerPairMultiplication G n m a b).linear
      (((PiTensorProduct.tprod R f) ⊗ₜ[R] PiTensorProduct.tprod R g) ⊗ₜ[R]
        ((PiTensorProduct.tprod R x) ⊗ₜ[R] PiTensorProduct.tprod R y)) =
      (PiTensorProduct.tprod R (Fin.append f x)) ⊗ₜ[R]
        PiTensorProduct.tprod R (Fin.append g y) := by
  simp only [tensorPowerPairMultiplication,LinearMap.comp_apply,LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorComm_tmul,TensorProduct.map_tmul,tensorPowerMultiplication,
    ← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
/-- In particular, multiplication on `T(V) ⊗ T(V∨)` is an actual pure morphism. -/
def tensorDualPowerMultiplication (H : FieldPureHodgeStructure R V k) (n m a b : ℕ) :=
  H.tensorPowerPairMultiplication H.dual n m a b
end FieldPureHodgeStructure
end CodexAIGC.MixedHodge