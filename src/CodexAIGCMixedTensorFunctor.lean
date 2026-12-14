import CodexAIGCMixedTensor

/-! Canonical symmetry for the actual mixed tensor convolution (Examples 3.2(2)). -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge

section Generic
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

theorem tensorSubspace_comm_le (P : Submodule K M) (Q : Submodule K N) :
    (tensorSubspace P Q).map (TensorProduct.comm K M N).toLinearMap ≤ tensorSubspace Q P := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  refine ⟨(TensorProduct.comm K P Q) t, ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.mapIncl]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorConvolution_comm_le (P : ℤ → Submodule K M) (Q : ℤ → Submodule K N) (n : ℤ) :
    (⨆ i : ℤ, tensorSubspace (P i) (Q (n-i))).map
      (TensorProduct.comm K M N).toLinearMap ≤ ⨆ i : ℤ, tensorSubspace (Q i) (P (n-i)) := by
  rw [Submodule.map_iSup]
  refine iSup_le fun i => ?_
  have he : n-(n-i)=i := by omega
  exact (tensorSubspace_comm_le _ _).trans (by
    simpa only [he] using le_iSup (fun j : ℤ => tensorSubspace (Q j) (P (n-j))) (n-i))
end Generic

section Mixed
open Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
theorem tensorComplexification_comm_naturality :
    ((TensorProduct.comm ℚ V U).toLinearMap.baseChange ℂ).comp
      (tensorComplexificationEquiv (V := V) (U := U)).symm.toLinearMap =
    (tensorComplexificationEquiv (V := U) (U := V)).symm.toLinearMap.comp
      (TensorProduct.comm ℂ (Carrier V) (Carrier U)).toLinearMap := by
  ext v u
  simp [tensorComplexificationEquiv_symm_tmul]

/-- Canonical tensor symmetry preserves both actual convolution filtrations. -/
def MixedHodgeMorphism.tensorComm (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    MixedHodgeMorphism (H.tensor G) (G.tensor H) where
  linear := (TensorProduct.comm ℚ V U).toLinearMap
  weight_preserves := by
    intro n
    rw [MixedHodgeStructure.tensor_weight_step, MixedHodgeStructure.tensor_weight_step]
    exact tensorConvolution_comm_le _ _ n
  hodge_preserves := by
    intro p
    rw [MixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp,
      tensorComplexification_comm_naturality, Submodule.map_comp,
      MixedHodgeStructure.tensor_hodge_step]
    exact Submodule.map_mono (tensorConvolution_comm_le _ _ p)

@[simp] theorem MixedHodgeMorphism.tensorComm_tmul (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (v : V) (u : U) :
    (tensorComm H G).linear (v ⊗ₜ[ℚ] u) = u ⊗ₜ[ℚ] v := rfl

@[simp] theorem MixedHodgeMorphism.tensorComm_comp (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) :
    (tensorComm G H).comp (tensorComm H G) = id (H.tensor G) := by
  apply linear_ext
  ext v u
  rfl
end Mixed


section SymmetryNaturality
variable {V U V' U' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup U'] [Module ℚ U'] [FiniteDimensional ℚ U']
  {H : MixedHodgeStructure V} {G : MixedHodgeStructure U}
  {H' : MixedHodgeStructure V'} {G' : MixedHodgeStructure U'}

/-- Symmetry is natural for the actual mixed tensor morphisms. -/
theorem MixedHodgeMorphism.tensorComm_naturality
    (f : MixedHodgeMorphism H H') (g : MixedHodgeMorphism G G') :
    (tensorComm H' G').comp (f.tensor g) = (g.tensor f).comp (tensorComm H G) := by
  apply linear_ext
  ext v u
  rfl
end SymmetryNaturality

 end CodexAIGC.MixedHodge
