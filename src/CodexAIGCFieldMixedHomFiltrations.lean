import CodexAIGCFieldMixedHomEvaluation
import CodexAIGCMixedHomFiltrationHelpers
import CodexAIGCScalarExtensionEquivalences
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
def field_tensorDualComplexEquiv :
    Carrier (K := K) (Module.Dual K V) ⊗[ℂ] Carrier (K := K) U ≃ₗ[ℂ]
      Module.Dual ℂ (Carrier (K := K) V) ⊗[ℂ] Carrier (K := K) U :=
  TensorProduct.congr FieldDual.dualComplexificationEquiv (LinearEquiv.refl ℂ (Carrier (K := K) U))

omit [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_tensorDualHom_comparison (y : Carrier (K := K) (Module.Dual K V) ⊗[ℂ] Carrier (K := K) U) :
    dualTensorHomEquiv ℂ (Carrier (K := K) V) (Carrier (K := K) U) (field_tensorDualComplexEquiv y) =
      FieldHom.homComplexification ((dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ
        (FieldTensor.tensorComplexificationEquiv.symm y)) := by
  apply LinearMap.ext
  intro x
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [FieldHom.complexified_tensor_to_hom]
    rfl

omit [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_tensorDualHom_inverse_comparison (a : Carrier (K := K) (V →ₗ[K] U)) :
    field_tensorDualComplexEquiv
      (FieldTensor.tensorComplexificationEquiv ((dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ a)) =
        (dualTensorHomEquiv ℂ (Carrier (K := K) V) (Carrier (K := K) U)).symm (FieldHom.homComplexification a) := by
  apply (dualTensorHomEquiv ℂ (Carrier (K := K) V) (Carrier (K := K) U)).injective
  rw [LinearEquiv.apply_symm_apply, field_tensorDualHom_comparison,
    LinearEquiv.symm_apply_apply]
  have he : ((dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ).comp
      ((dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    have h : (dualTensorHomEquiv K V U).toLinearMap.comp
        (dualTensorHomEquiv K V U).symm.toLinearMap = LinearMap.id := by ext; simp
    rw [h, LinearMap.baseChange_id]
  change FieldHom.homComplexification
    ((((dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ).comp
      ((dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ)) a) = _
  rw [he]
  rfl

omit [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
private theorem field_tensorDualHom_mem_of_actual (P : ℤ → Submodule ℂ (Carrier (K := K) V))
    (Q : ℤ → Submodule ℂ (Carrier (K := K) U)) (a : Carrier (K := K) (V →ₗ[K] U))
    (ht : (dualTensorHomEquiv ℂ (Carrier (K := K) V) (Carrier (K := K) U)).symm (FieldHom.homComplexification a) ∈
      ⨆ i : ℤ, tensorSubspace (P i).dualAnnihilator (Q i)) :
    (dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ a ∈
      (⨆ i : ℤ, tensorSubspace (FieldDual.fieldDualAnnihilator (P i)) (Q i)).map
        FieldTensor.tensorComplexificationEquiv.symm.toLinearMap := by
  rw [← field_tensorDualHom_inverse_comparison] at ht
  have hl : (⨆ i : ℤ, tensorSubspace (P i).dualAnnihilator (Q i)).map
      (field_tensorDualComplexEquiv (V := V) (U := U)).symm.toLinearMap ≤
    ⨆ i : ℤ, tensorSubspace (FieldDual.fieldDualAnnihilator (P i)) (Q i) := by
    change (⨆ i : ℤ, tensorSubspace (P i).dualAnnihilator (Q i)).map
      (TensorProduct.map FieldDual.dualComplexificationEquiv.symm.toLinearMap
        (LinearMap.id : Carrier (K := K) U →ₗ[ℂ] Carrier (K := K) U)) ≤ _
    rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    refine (tensorSubspace_map_le_of_preserves (P i).dualAnnihilator (Q i)
      (FieldDual.fieldDualAnnihilator (P i)) (Q i) FieldDual.dualComplexificationEquiv.symm.toLinearMap
      LinearMap.id ?_ (by intro x hx; exact hx)).trans
        (le_iSup (fun j : ℤ => tensorSubspace (FieldDual.fieldDualAnnihilator (P j)) (Q j)) i)
    intro x hx
    change FieldDual.dualComplexificationEquiv (FieldDual.dualComplexificationEquiv.symm x) ∈ (P i).dualAnnihilator
    rw [LinearEquiv.apply_symm_apply]
    exact hx
  have hy := hl ⟨_, ht, (field_tensorDualComplexEquiv (V := V) (U := U)).symm_apply_apply _⟩
  exact ⟨_, hy, FieldTensor.tensorComplexificationEquiv.symm_apply_apply _⟩

set_option backward.defeqAttrib.useBackward true in
theorem FieldMixedHodgeStructure.hom_weight_complex_step (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (n : ℤ) :
    (H.hom G).weight.fieldComplexify.step n =
      ((⨆ i : ℤ, tensorSubspace
        (FieldDual.fieldDualAnnihilator (H.weight.fieldComplexify.step (-i-1)))
        (G.weight.fieldComplexify.step (n-i))).map FieldTensor.tensorComplexificationEquiv.symm.toLinearMap).comap
          ((dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ) := by
  change (((H.dual.tensor G).weight.step n).comap
    (dualTensorHomEquiv K V U).symm.toLinearMap).baseChange ℂ = _
  rw [ScalarExtensionEquivalences.baseChange_comap (A := ℂ)
    ((H.dual.tensor G).weight.step n) (dualTensorHomEquiv K V U ).symm]
  change ((FieldTensor.mixedTensorWeight H.dual G).fieldComplexify.step n).comap
    ((dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ) = _
  rw [FieldTensor.mixedTensorWeight_complex_step]
  simp only [FieldMixedHodgeStructure.dual, IncreasingFiltration.fieldDualWeight_complex_step]

theorem FieldMixedHodgeStructure.hom_weight_complex_of_shift (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r : ℤ) (a : Carrier (K := K) (V →ₗ[K] U))
    (hf : ∀ s x, x ∈ H.weight.fieldComplexify.step s →
      FieldHom.homComplexification a x ∈ G.weight.fieldComplexify.step (s+r)) :
    a ∈ (H.hom G).weight.fieldComplexify.step r := by
  let A : ℤ × ℤ → Submodule ℂ (Carrier (K := K) V) := fun i => H.deligneComponent i.1 i.2
  have hF : ∀ s, H.weight.fieldComplexify.step s =
      ⨆ i : ℤ × ℤ, ⨆ (_ : i.1+i.2 ≤ s), A i := by
    intro s
    simpa only [iSup_subtype] using H.deligne_weight_eq_iSup s
  have ht := tensorHom_increasing_reverse_internal A H.deligneComponents_isInternal
    (fun i => i.1+i.2) H.weight.fieldComplexify.step G.weight.fieldComplexify.step hF r
      (FieldHom.homComplexification a) hf
  rw [hom_weight_complex_step]
  exact field_tensorDualHom_mem_of_actual (fun i => H.weight.fieldComplexify.step (-i-1))
    (fun i => G.weight.fieldComplexify.step (r-i)) a ht

theorem FieldMixedHodgeStructure.hom_weight_step_iff (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r : ℤ) (a : V →ₗ[K] U) :
    a ∈ (H.hom G).weight.step r ↔ ∀ s x, x ∈ H.weight.step s →
      a x ∈ G.weight.step (s+r) := by
  constructor
  · intro ha s x hx
    simpa only [add_comm r s] using H.hom_weight_evaluation G r s ha hx
  · intro hf
    apply field_mem_of_one_tmul_mem ((H.hom G).weight.step r) a
    apply H.hom_weight_complex_of_shift G r ((1 : ℂ) ⊗ₜ[K] a)
    intro s x hx
    rw [FieldHom.homComplexification_tmul, one_smul]
    have hs : (H.weight.step s).map a ≤ G.weight.step (s+r) := by
      rintro y ⟨z, hz, rfl⟩
      exact hf s z hz
    have hc := Submodule.baseChange_mono ℂ hs
    rw [baseChange_map] at hc
    exact hc ⟨x, hx, rfl⟩

theorem FieldMixedHodgeStructure.hom_hodge_step_iff (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r : ℤ) (a : Carrier (K := K) (V →ₗ[K] U)) :
    a ∈ (H.hom G).hodge.step r ↔ ∀ s x, x ∈ H.hodge.step s →
      FieldHom.homComplexification a x ∈ G.hodge.step (s+r) := by
  constructor
  · intro ha s x hx
    simpa only [add_comm r s] using H.hom_hodge_evaluation G r s ha hx
  · intro hf
    let A : ℤ × ℤ → Submodule ℂ (Carrier (K := K) V) := fun i => H.deligneComponent i.1 i.2
    have hF : ∀ s, H.hodge.step s = ⨆ i : ℤ × ℤ, ⨆ (_ : s ≤ i.1), A i := by
      intro s
      simpa only [iSup_subtype] using H.deligne_hodge_eq_iSup s
    have ht := tensorHom_decreasing_reverse_internal A H.deligneComponents_isInternal
      (fun i => i.1) H.hodge.step G.hodge.step hF r (FieldHom.homComplexification a) hf
    rw [← field_tensorDualHom_inverse_comparison] at ht
    have hl : (⨆ i : ℤ, tensorSubspace (H.hodge.step (1-i)).dualAnnihilator
        (G.hodge.step (r-i))).map (field_tensorDualComplexEquiv (V := V) (U := U)).symm.toLinearMap ≤
      ⨆ i : ℤ, tensorSubspace (FieldDual.fieldDualAnnihilator (H.hodge.step (1-i)))
        (G.hodge.step (r-i)) := by
      change (⨆ i : ℤ, tensorSubspace (H.hodge.step (1-i)).dualAnnihilator
        (G.hodge.step (r-i))).map
          (TensorProduct.map FieldDual.dualComplexificationEquiv.symm.toLinearMap (LinearMap.id : Carrier (K := K) U →ₗ[ℂ] Carrier (K := K) U)) ≤ _
      rw [Submodule.map_iSup]
      refine iSup_le fun i => ?_
      refine (tensorSubspace_map_le_of_preserves (H.hodge.step (1-i)).dualAnnihilator
        (G.hodge.step (r-i)) (FieldDual.fieldDualAnnihilator (H.hodge.step (1-i)))
        (G.hodge.step (r-i)) FieldDual.dualComplexificationEquiv.symm.toLinearMap LinearMap.id
        ?_ (by intro x hx; exact hx)).trans (le_iSup
          (fun j : ℤ => tensorSubspace (FieldDual.fieldDualAnnihilator (H.hodge.step (1-j)))
            (G.hodge.step (r-j))) i)
      intro x hx
      change FieldDual.dualComplexificationEquiv (FieldDual.dualComplexificationEquiv.symm x) ∈ (H.hodge.step (1-i)).dualAnnihilator
      rw [LinearEquiv.apply_symm_apply]
      exact hx
    have hy := hl ⟨_, ht, (field_tensorDualComplexEquiv (V := V) (U := U)).symm_apply_apply _⟩
    change (dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ a ∈
      (⨆ i : ℤ, tensorSubspace (FieldDual.fieldDualAnnihilator (H.hodge.step (1-i)))
        (G.hodge.step (r-i))).map FieldTensor.tensorComplexificationEquiv.symm.toLinearMap
    exact ⟨_, hy, FieldTensor.tensorComplexificationEquiv.symm_apply_apply _⟩

def FieldMixedHodgeStructure.homWeightShiftSubmodule (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r : ℤ) : Submodule K (V →ₗ[K] U) where
  carrier := {a | ∀ s x, x ∈ H.weight.step s → a x ∈ G.weight.step (s+r)}
  zero_mem' := by intro s x hx; simp
  add_mem' := by
    intro a b ha hb s x hx
    exact Submodule.add_mem _ (ha s x hx) (hb s x hx)
  smul_mem' := by
    intro z a ha s x hx
    exact Submodule.smul_mem _ z (ha s x hx)

def FieldMixedHodgeStructure.homHodgeShiftSubmodule (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r : ℤ) : Submodule ℂ (Carrier (K := K) (V →ₗ[K] U)) where
  carrier := {a | ∀ s x, x ∈ H.hodge.step s → FieldHom.homComplexification a x ∈ G.hodge.step (s+r)}
  zero_mem' := by intro s x hx; simp
  add_mem' := by
    intro a b ha hb s x hx
    simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ (ha s x hx) (hb s x hx)
  smul_mem' := by
    intro z a ha s x hx
    simpa only [map_smul, LinearMap.smul_apply] using Submodule.smul_mem _ z (ha s x hx)

theorem FieldMixedHodgeStructure.hom_weight_step (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r : ℤ) :
    (H.hom G).weight.step r = H.homWeightShiftSubmodule G r := by
  ext a
  exact H.hom_weight_step_iff G r a

theorem FieldMixedHodgeStructure.hom_hodge_step (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r : ℤ) :
    (H.hom G).hodge.step r = H.homHodgeShiftSubmodule G r := by
  ext a
  exact H.hom_hodge_step_iff G r a


end CodexAIGC.MixedHodge
