import CodexAIGCFieldMixedHomComparison
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
private theorem tensorHom_weight_map_le (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (r s : ℤ) (x : V) (hx : x ∈ H.weight.step s) :
    ((H.dual.tensor G).weight.step r).map (dualTensorHomEquiv K V U).toLinearMap ≤
      (G.weight.step (r+s)).comap (LinearMap.applyₗ x) := by
  rw [FieldMixedHodgeStructure.tensor_weight_step, Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
  change dualTensorHomEquiv K V U (TensorProduct.mapIncl _ _ u) x ∈ G.weight.step (r+s)
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ ha hb
  | tmul a b =>
    change a.val x • b.val ∈ G.weight.step (r+s)
    by_cases hi : i+s<0
    · have ha : a.val ∈ (H.weight.step (-i-1)).dualAnnihilator := a.property
      have hz := (Submodule.mem_dualAnnihilator a.val).mp ha x (H.weight.monotone (by omega) hx)
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (G.weight.monotone (by omega) b.property)

private theorem tensorHom_hodge_map_le (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (r s : ℤ) (x : Carrier (K:=K) V) (hx : x ∈ H.hodge.step s) :
    ((H.dual.tensor G).hodge.step r).map ((dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ) ≤
      (G.hodge.step (r+s)).comap ((LinearMap.applyₗ x).comp FieldHom.homComplexification) := by
  rw [FieldMixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp, Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
  change FieldHom.homComplexification ((dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ
    (FieldTensor.tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u))) x ∈ G.hodge.step (r+s)
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ ha hb
  | tmul a b =>
    change FieldHom.homComplexification ((dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ
      (FieldTensor.tensorComplexificationEquiv.symm (a.val ⊗ₜ[ℂ] b.val))) x ∈ _
    rw [FieldHom.complexified_tensor_to_hom]
    by_cases hi : 0 < i + s
    · have ha : a.val ∈ FieldDual.fieldDualAnnihilator (H.hodge.step (1-i)) := a.property
      have hz := (FieldDual.mem_fieldDualAnnihilator _ _).mp ha x (H.hodge.antitone (by omega) hx)
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (G.hodge.antitone (by omega) b.property)

theorem FieldMixedHodgeStructure.hom_weight_evaluation (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r s : ℤ) {a : V →ₗ[K] U} {x : V}
    (ha : a ∈ (H.hom G).weight.step r) (hx : x ∈ H.weight.step s) :
    a x ∈ G.weight.step (r+s) := by
  let e := dualTensorHomEquiv K V U
  have ht : a ∈ ((H.dual.tensor G).weight.step r).map e.toLinearMap :=
    ⟨e.symm a, ha, e.apply_symm_apply a⟩
  exact tensorHom_weight_map_le H G r s x hx ht

theorem FieldMixedHodgeStructure.hom_hodge_evaluation (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (r s : ℤ) {a : Carrier (K:=K) (V →ₗ[K] U)} {x : Carrier (K:=K) V}
    (ha : a ∈ (H.hom G).hodge.step r) (hx : x ∈ H.hodge.step s) :
    FieldHom.homComplexification a x ∈ G.hodge.step (r+s) := by
  let e := (dualTensorHomEquiv K V U).baseChange K ℂ _ _
  have ht : a ∈ ((H.dual.tensor G).hodge.step r).map e.toLinearMap := by
    refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
    change (dualTensorHomEquiv K V U).symm.toLinearMap.baseChange ℂ a ∈
      (H.dual.tensor G).hodge.step r at ha
    change e.symm a ∈ (H.dual.tensor G).hodge.step r
    simpa only [e, ← LinearEquiv.coe_toLinearMap, ← LinearEquiv.baseChange_symm,
      LinearEquiv.coe_baseChange] using ha
  have he : e.toLinearMap = (dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ :=
    LinearEquiv.coe_baseChange K ℂ _ _ _
  rw [he] at ht
  exact tensorHom_hodge_map_le H G r s x hx ht


def FieldMixedHodgeStructure.homEvaluation (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) :
    FieldMixedHodgeMorphism ((H.hom G).tensor H) G where
  linear := FieldHom.fieldHomEvaluation
  weight_preserves := by
    intro n
    rw [FieldMixedHodgeStructure.tensor_weight_step, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
    change FieldHom.fieldHomEvaluation (TensorProduct.mapIncl _ _ u) ∈ G.weight.step n
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
    | tmul a b =>
      change a.val b.val ∈ G.weight.step n
      simpa only [add_sub_cancel] using H.hom_weight_evaluation G i (n-i) a.property b.property
  hodge_preserves := by
    intro p
    rw [FieldMixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
    change FieldHom.fieldHomEvaluation.baseChange ℂ
      (FieldTensor.tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u)) ∈ G.hodge.step p
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
    | tmul a b =>
      change FieldHom.fieldHomEvaluation.baseChange ℂ
        (FieldTensor.tensorComplexificationEquiv.symm (a.val ⊗ₜ[ℂ] b.val)) ∈ G.hodge.step p
      rw [FieldHom.complexified_hom_evaluation]
      simpa only [add_sub_cancel] using H.hom_hodge_evaluation G i (p-i) a.property b.property

@[simp] theorem FieldMixedHodgeStructure.homEvaluation_linear (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) : (H.homEvaluation G).linear = FieldHom.fieldHomEvaluation := rfl

end CodexAIGC.MixedHodge
