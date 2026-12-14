import CodexAIGCMixedTensorAssociator
import CodexAIGCPureToMixed

/-! The actual rational tensor unit Q(0). -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
section Generic
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem tensorSubspace_lid_le (P : Submodule K K) (Q : Submodule K M) :
    (tensorSubspace P Q).map (TensorProduct.lid K M).toLinearMap ≤ Q := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa [TensorProduct.mapIncl] using Q.smul_mem (a : K) b.property
  | add a b ha hb => simpa only [map_add] using Q.add_mem ha hb

theorem tensorSubspace_bot_left' {A : Type*} [AddCommGroup A] [Module K A]
    (Q : Submodule K M) :
    tensorSubspace (⊥ : Submodule K A) Q = ⊥ := by
  simp [tensorSubspace, TensorProduct.range_mapIncl]
end Generic
section Unit
open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def tensorUnitComplexScalar : Carrier ℚ ≃ₗ[ℂ] ℂ := TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ

theorem tensorComplexification_lid_naturality :
    ((TensorProduct.lid ℚ V).toLinearMap.baseChange ℂ).comp
      tensorComplexificationEquiv.symm.toLinearMap =
    (TensorProduct.lid ℂ (Carrier V)).toLinearMap.comp
      (TensorProduct.map tensorUnitComplexScalar.toLinearMap (LinearMap.id : Carrier V →ₗ[ℂ] Carrier V)) := by
  ext q
  simp [tensorComplexificationEquiv_symm_tmul, tensorUnitComplexScalar,
    TensorProduct.AlgebraTensorModule.rid_tmul]

theorem tensorComplexification_lid_inverse (x : Carrier V) :
    ((TensorProduct.lid ℚ V).symm.toLinearMap.baseChange ℂ) x =
      tensorComplexificationEquiv.symm ((1 ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℂ] x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp [tensorComplexificationEquiv_symm_tmul]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

variable [FiniteDimensional ℚ V]

/-- Canonical left tensor unit, preserving the actual W/F convolutions. -/
def MixedHodgeMorphism.tensorLid (H : MixedHodgeStructure V) :
    MixedHodgeMorphism ((rationalTateMixed 0).tensor H) H where
  linear := (TensorProduct.lid ℚ V).toLinearMap
  weight_preserves := by
    intro n
    rw [MixedHodgeStructure.tensor_weight_step, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    by_cases hi : i < 0
    · simp [rationalTateMixed_weight_step, hi, tensorSubspace_bot_left']
    · refine (tensorSubspace_lid_le _ _).trans (H.weight.monotone (by omega))
  hodge_preserves := by
    intro p
    rw [MixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp,
      tensorComplexification_lid_naturality, Submodule.map_comp]
    simp only [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    by_cases hi : i ≤ 0
    · rw [tensorSubspace_map_eq, Submodule.map_id]
      exact (tensorSubspace_lid_le _ _).trans (H.hodge.antitone (by omega))
    · simp [rationalTateMixed_hodge_step, hi, tensorSubspace_bot_left']

/-- Canonical inverse left unit; its preservation is proved by the degree-zero summand. -/
def MixedHodgeMorphism.tensorLidInv (H : MixedHodgeStructure V) :
    MixedHodgeMorphism H ((rationalTateMixed 0).tensor H) where
  linear := (TensorProduct.lid ℚ V).symm.toLinearMap
  weight_preserves := by
    intro n y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [MixedHodgeStructure.tensor_weight_step]
    have he : 1 ⊗ₜ[ℚ] x ∈ tensorSubspace ((rationalTateMixed 0).weight.step 0) (H.weight.step (n-0)) := by
      refine ⟨(⟨1, by simp⟩ ⊗ₜ[ℚ] ⟨x, by simpa using hx⟩), rfl⟩
    exact (le_iSup (fun i : ℤ => tensorSubspace ((rationalTateMixed 0).weight.step i) (H.weight.step (n-i))) 0) he
  hodge_preserves := by
    intro p y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [tensorComplexification_lid_inverse, MixedHodgeStructure.tensor_hodge_step]
    refine ⟨(1 ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℂ] x, ?_, rfl⟩
    apply (le_iSup (fun i : ℤ => tensorSubspace ((rationalTateMixed 0).hodge.step i) (H.hodge.step (p-i))) 0)
    refine ⟨(⟨1 ⊗ₜ[ℚ] (1 : ℚ), by simp⟩ ⊗ₜ[ℂ] ⟨x, by simpa using hx⟩), rfl⟩
end Unit
section Coherence
variable {V U : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
namespace MixedHodgeMorphism

def tensorRid (H : MixedHodgeStructure V) :
    MixedHodgeMorphism (H.tensor (rationalTateMixed 0)) H :=
  (tensorLid H).comp (tensorComm H (rationalTateMixed 0))

def tensorRidInv (H : MixedHodgeStructure V) :
    MixedHodgeMorphism H (H.tensor (rationalTateMixed 0)) :=
  (tensorComm (rationalTateMixed 0) H).comp (tensorLidInv H)

@[simp] theorem tensorLid_linear (H : MixedHodgeStructure V) :
    (tensorLid H).linear = (TensorProduct.lid ℚ V).toLinearMap := rfl

@[simp] theorem tensorLidInv_linear (H : MixedHodgeStructure V) :
    (tensorLidInv H).linear = (TensorProduct.lid ℚ V).symm.toLinearMap := rfl

@[simp] theorem tensorRid_linear (H : MixedHodgeStructure V) :
    (tensorRid H).linear = (TensorProduct.rid ℚ V).toLinearMap := by
  ext v
  rfl

@[simp] theorem tensorRidInv_linear (H : MixedHodgeStructure V) :
    (tensorRidInv H).linear = (TensorProduct.rid ℚ V).symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  rfl

@[simp] theorem tensorLid_comp_inv (H : MixedHodgeStructure V) :
    (tensorLid H).comp (tensorLidInv H) = id H := by
  apply linear_ext
  apply LinearMap.ext
  intro x
  exact (TensorProduct.lid ℚ V).apply_symm_apply x

@[simp] theorem tensorLidInv_comp (H : MixedHodgeStructure V) :
    (tensorLidInv H).comp (tensorLid H) = id ((rationalTateMixed 0).tensor H) := by
  apply linear_ext
  apply LinearMap.ext
  intro x
  exact (TensorProduct.lid ℚ V).symm_apply_apply x

@[simp] theorem tensorRid_comp_inv (H : MixedHodgeStructure V) :
    (tensorRid H).comp (tensorRidInv H) = id H := by
  apply linear_ext
  apply LinearMap.ext
  intro x
  simp [tensorRid, tensorRidInv, tensorLid, tensorLidInv, tensorComm, comp, id]

@[simp] theorem tensorRidInv_comp (H : MixedHodgeStructure V) :
    (tensorRidInv H).comp (tensorRid H) = id (H.tensor (rationalTateMixed 0)) := by
  apply linear_ext
  ext v
  simp [tensorRid, tensorRidInv, tensorLid, tensorLidInv, tensorComm, comp, id]

theorem tensorLid_naturality {H : MixedHodgeStructure V} {G : MixedHodgeStructure U}
    (f : MixedHodgeMorphism H G) :
    (tensorLid G).comp ((id (rationalTateMixed 0)).tensor f) = f.comp (tensorLid H) := by
  apply linear_ext
  ext v
  simp [tensorLid, comp, id]

theorem tensorRid_naturality {H : MixedHodgeStructure V} {G : MixedHodgeStructure U}
    (f : MixedHodgeMorphism H G) :
    (tensorRid G).comp (f.tensor (id (rationalTateMixed 0))) = f.comp (tensorRid H) := by
  apply linear_ext
  ext v
  simp [tensorRid, tensorLid, tensorComm, comp, id]

/-- Triangle identity for the actual mixed tensor associator and unit maps. -/
theorem tensorUnit_triangle (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    ((id H).tensor (tensorLid G)).comp (tensorAssoc H (rationalTateMixed 0) G) =
      (tensorRid H).tensor (id G) := by
  apply linear_ext
  ext v u
  simp [tensorAssoc, tensorRid, tensorLid, tensorComm, comp, id]
end MixedHodgeMorphism
end Coherence
end CodexAIGC.MixedHodge
