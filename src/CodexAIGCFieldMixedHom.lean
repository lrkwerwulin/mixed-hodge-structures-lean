import CodexAIGCFieldMixedDual
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- The actual space of K-linear maps carries the tensor-dual mixed structure. -/
def FieldMixedHodgeStructure.hom (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) : FieldMixedHodgeStructure K (V →ₗ[K] U) :=
  (H.dual.tensor G).transport (dualTensorHomEquiv K V U).symm

@[simp] theorem FieldMixedHodgeStructure.hom_weight_step_convolution
    (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) (n : ℤ) :
    (H.hom G).weight.step n =
      (⨆ i : ℤ, tensorSubspace ((H.weight.step (-i-1)).dualAnnihilator)
        (G.weight.step (n-i))).comap (dualTensorHomEquiv K V U).symm.toLinearMap := rfl

@[simp] theorem FieldMixedHodgeStructure.hom_hodge_step_convolution
    (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) (p : ℤ) :
    (H.hom G).hodge.step p =
      ((⨆ i : ℤ, tensorSubspace (FieldDual.fieldDualAnnihilator (H.hodge.step (1-i)))
        (G.hodge.step (p-i))).map FieldTensor.tensorComplexificationEquiv.symm.toLinearMap).comap
          ((dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ) := rfl

end CodexAIGC.MixedHodge