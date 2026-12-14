import CodexAIGCFieldMixedTensorSymmetry
import CodexAIGCMixedTensorAssociator

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
section Assembly
open FieldComplexification
variable {V U T : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]

def fieldTensorLeftComplexAssembly :
    ((FieldComplexification.Carrier (K := K) V ⊗[ℂ] FieldComplexification.Carrier (K := K) U) ⊗[ℂ] FieldComplexification.Carrier (K := K) T) →ₗ[ℂ] FieldComplexification.Carrier (K := K) ((V ⊗[K] U) ⊗[K] T) :=
  FieldTensor.tensorComplexificationEquiv.symm.toLinearMap.comp
    (TensorProduct.map FieldTensor.tensorComplexificationEquiv.symm.toLinearMap (LinearMap.id : FieldComplexification.Carrier (K := K) T →ₗ[ℂ] FieldComplexification.Carrier (K := K) T))

def fieldTensorRightComplexAssembly :
    (FieldComplexification.Carrier (K := K) V ⊗[ℂ] (FieldComplexification.Carrier (K := K) U ⊗[ℂ] FieldComplexification.Carrier (K := K) T)) →ₗ[ℂ] FieldComplexification.Carrier (K := K) (V ⊗[K] (U ⊗[K] T)) :=
  FieldTensor.tensorComplexificationEquiv.symm.toLinearMap.comp
    (TensorProduct.map (LinearMap.id : FieldComplexification.Carrier (K := K) V →ₗ[ℂ] FieldComplexification.Carrier (K := K) V) FieldTensor.tensorComplexificationEquiv.symm.toLinearMap)

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldTensorComplexification_assoc_naturality :
    ((TensorProduct.assoc K V U T).toLinearMap.baseChange ℂ).comp fieldTensorLeftComplexAssembly =
    fieldTensorRightComplexAssembly.comp (TensorProduct.assoc ℂ (FieldComplexification.Carrier (K := K) V) (FieldComplexification.Carrier (K := K) U) (FieldComplexification.Carrier (K := K) T)).toLinearMap := by
  ext v u t
  simp [fieldTensorLeftComplexAssembly, fieldTensorRightComplexAssembly,
    FieldTensor.tensorComplexificationEquiv_symm_tmul]
end Assembly

section HodgeAssembly
open FieldComplexification
variable {V U T : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]

theorem fieldTensorLeft_hodge_assembly (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (J : FieldMixedHodgeStructure K T) (p : ℤ) :
    ((H.tensor G).tensor J).hodge.step p =
    (⨆ a : ℤ, tensorSubspace (⨆ b : ℤ, tensorSubspace (H.hodge.step b) (G.hodge.step (a-b)))
      (J.hodge.step (p-a))).map fieldTensorLeftComplexAssembly := by
  simp only [FieldMixedHodgeStructure.tensor_hodge_step, fieldTensorLeftComplexAssembly,
    Submodule.map_comp, Submodule.map_iSup, tensorSubspace_map_eq, Submodule.map_id]

theorem fieldTensorRight_hodge_assembly (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (J : FieldMixedHodgeStructure K T) (p : ℤ) :
    (H.tensor (G.tensor J)).hodge.step p =
    (⨆ b : ℤ, tensorSubspace (H.hodge.step b) (⨆ c : ℤ, tensorSubspace (G.hodge.step c)
      (J.hodge.step (p-b-c)))).map fieldTensorRightComplexAssembly := by
  simp only [FieldMixedHodgeStructure.tensor_hodge_step, fieldTensorRightComplexAssembly,
    Submodule.map_comp, Submodule.map_iSup, tensorSubspace_map_eq, Submodule.map_id]

/-- The canonical rational associator preserves the actual mixed tensor filtrations. -/
def FieldMixedHodgeMorphism.tensorAssoc (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (J : FieldMixedHodgeStructure K T) : FieldMixedHodgeMorphism ((H.tensor G).tensor J) (H.tensor (G.tensor J)) where
  linear := (TensorProduct.assoc K V U T).toLinearMap
  weight_preserves := by
    intro n
    simp only [FieldMixedHodgeStructure.tensor_weight_step]
    exact tensorConvolution_assoc_le _ _ _ n
  hodge_preserves := by
    intro p
    rw [fieldTensorLeft_hodge_assembly, ← Submodule.map_comp,
      fieldTensorComplexification_assoc_naturality, Submodule.map_comp, fieldTensorRight_hodge_assembly]
    exact Submodule.map_mono (tensorConvolution_assoc_le _ _ _ p)

@[simp] theorem FieldMixedHodgeMorphism.tensorAssoc_tmul (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (J : FieldMixedHodgeStructure K T) (v : V) (u : U) (t : T) :
    (tensorAssoc H G J).linear ((v ⊗ₜ[K] u) ⊗ₜ[K] t) = v ⊗ₜ[K] (u ⊗ₜ[K] t) := rfl
end HodgeAssembly

section Inverse
variable {V U T : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
namespace FieldMixedHodgeMorphism

/-- The inverse associator, derived from verified tensor symmetries and associativity. -/
def tensorAssocInv (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (J : FieldMixedHodgeStructure K T) : FieldMixedHodgeMorphism (H.tensor (G.tensor J)) ((H.tensor G).tensor J) :=
  (tensorComm J (H.tensor G)).comp
    (((id J).tensor (tensorComm G H)).comp
      ((tensorAssoc J G H).comp
        ((tensorComm H (J.tensor G)).comp ((id H).tensor (tensorComm G J)))))

@[simp] theorem tensorAssocInv_linear (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (J : FieldMixedHodgeStructure K T) :
    (tensorAssocInv H G J).linear = (TensorProduct.assoc K V U T).symm.toLinearMap := by
  ext v u t
  rfl

@[simp] theorem tensorAssocInv_comp (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (J : FieldMixedHodgeStructure K T) :
    (tensorAssocInv H G J).comp (tensorAssoc H G J) = id ((H.tensor G).tensor J) := by
  apply linear_ext
  ext v u t
  rfl

@[simp] theorem tensorAssoc_comp_inv (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (J : FieldMixedHodgeStructure K T) :
    (tensorAssoc H G J).comp (tensorAssocInv H G J) = id (H.tensor (G.tensor J)) := by
  apply linear_ext
  ext v u t
  rfl
end FieldMixedHodgeMorphism
end Inverse

section Naturality
variable {V U T V' U' T' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
  [AddCommGroup T'] [Module K T'] [FiniteDimensional K T']
  {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U} {J : FieldMixedHodgeStructure K T}
  {H' : FieldMixedHodgeStructure K V'} {G' : FieldMixedHodgeStructure K U'} {J' : FieldMixedHodgeStructure K T'}

theorem FieldMixedHodgeMorphism.tensorAssoc_naturality (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism G G') (h : FieldMixedHodgeMorphism J J') :
    (tensorAssoc H' G' J').comp ((f.tensor g).tensor h) =
      (f.tensor (g.tensor h)).comp (tensorAssoc H G J) := by
  apply linear_ext
  ext v u t
  rfl
end Naturality

section Pentagon
variable {V U T S : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]

/-- The canonical mixed tensor associator satisfies the pentagon identity. -/
theorem FieldMixedHodgeMorphism.tensorAssoc_pentagon (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (J : FieldMixedHodgeStructure K T) (L : FieldMixedHodgeStructure K S) :
    (tensorAssoc H G (J.tensor L)).comp (tensorAssoc (H.tensor G) J L) =
    ((id H).tensor (tensorAssoc G J L)).comp
      ((tensorAssoc H (G.tensor J) L).comp ((tensorAssoc H G J).tensor (id L))) := by
  apply linear_ext
  ext v u t s
  rfl
end Pentagon
end CodexAIGC.MixedHodge
