import CodexAIGCFieldMixedTensor
import CodexAIGCMixedTensorFunctor

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
section Mixed
open FieldComplexification
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

omit [FiniteDimensional K V] [FiniteDimensional K U] in
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldTensorComplexification_comm_naturality :
    ((TensorProduct.comm K V U).toLinearMap.baseChange ℂ).comp
      (FieldTensor.tensorComplexificationEquiv (V := V) (U := U)).symm.toLinearMap =
    (FieldTensor.tensorComplexificationEquiv (V := U) (U := V)).symm.toLinearMap.comp
      (TensorProduct.comm ℂ (FieldComplexification.Carrier (K := K) V) (FieldComplexification.Carrier (K := K) U)).toLinearMap := by
  ext v u
  simp [FieldTensor.tensorComplexificationEquiv_symm_tmul]

/-- Canonical tensor symmetry preserves both actual convolution filtrations. -/
def FieldMixedHodgeMorphism.tensorComm (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) :
    FieldMixedHodgeMorphism (H.tensor G) (G.tensor H) where
  linear := (TensorProduct.comm K V U).toLinearMap
  weight_preserves := by
    intro n
    rw [FieldMixedHodgeStructure.tensor_weight_step, FieldMixedHodgeStructure.tensor_weight_step]
    exact tensorConvolution_comm_le _ _ n
  hodge_preserves := by
    intro p
    rw [FieldMixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp,
      fieldTensorComplexification_comm_naturality, Submodule.map_comp,
      FieldMixedHodgeStructure.tensor_hodge_step]
    exact Submodule.map_mono (tensorConvolution_comm_le _ _ p)

@[simp] theorem FieldMixedHodgeMorphism.tensorComm_tmul (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (v : V) (u : U) :
    (tensorComm H G).linear (v ⊗ₜ[K] u) = u ⊗ₜ[K] v := rfl

@[simp] theorem FieldMixedHodgeMorphism.tensorComm_comp (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) :
    (tensorComm G H).comp (tensorComm H G) = id (H.tensor G) := by
  apply linear_ext
  ext v u
  rfl
end Mixed


section SymmetryNaturality
variable {V U V' U' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
  {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U}
  {H' : FieldMixedHodgeStructure K V'} {G' : FieldMixedHodgeStructure K U'}

/-- Symmetry is natural for the actual mixed tensor morphisms. -/
theorem FieldMixedHodgeMorphism.tensorComm_naturality
    (f : FieldMixedHodgeMorphism H H') (g : FieldMixedHodgeMorphism G G') :
    (tensorComm H' G').comp (f.tensor g) = (g.tensor f).comp (tensorComm H G) := by
  apply linear_ext
  ext v u
  rfl
end SymmetryNaturality

 end CodexAIGC.MixedHodge
