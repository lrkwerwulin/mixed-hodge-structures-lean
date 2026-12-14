import CodexAIGCFieldMixedSubquotients
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
namespace FieldPureHodgeStructure
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k : ℤ}
def transport (H : FieldPureHodgeStructure K U k) (e : V ≃ₗ[K] U) :
    FieldPureHodgeStructure K V k where
  hodge := H.hodge.comap (e.baseChange K ℂ V U).toLinearMap (e.baseChange K ℂ V U).injective
  opposed := by
    intro p
    change IsCompl ((H.hodge.step p).comap (e.toLinearMap.baseChange ℂ))
      (conjSubmodule ((H.hodge.step (k-p+1)).comap (e.toLinearMap.baseChange ℂ)))
    rw [field_conjSubmodule_comap_baseChange]
    exact (Submodule.orderIsoMapComap (e.baseChange K ℂ V U)).symm.isCompl_iff.mp (H.opposed p)
end FieldPureHodgeStructure
section Transport
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

def IncreasingFiltration.fieldComapGradedEquiv (W : IncreasingFiltration K U)
    (e : V ≃ₗ[K] U) (n : ℤ) :
    (W.comap e.toLinearMap e.injective).Graded n ≃ₗ[K] W.Graded n := by
  let en := e.ofSubmodule' (W.step n)
  apply Submodule.Quotient.equiv _ _ en
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨en.symm x, ?_, en.apply_symm_apply x⟩
    change e (en.symm x).val ∈ W.step (n-1)
    have h := congrArg Subtype.val (en.apply_symm_apply x)
    change e (en.symm x).val = x.val at h
    rw [h]
    exact hx

omit [FiniteDimensional K V] [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldComapGradedEquiv_projection (W : IncreasingFiltration K U)
    (e : V ≃ₗ[K] U) (n : ℤ) :
    ((W.fieldComapGradedEquiv e n).toLinearMap.baseChange ℂ).comp
      (fieldGradedProjection ((W.step n).comap e.toLinearMap)
        ((W.step (n-1)).comap e.toLinearMap)) =
    (fieldGradedProjection (W.step n) (W.step (n-1))).comp
      ((e.ofSubmodule' (W.step n)).toLinearMap.baseChange ℂ) := by
  simp only [fieldGradedProjection, ← LinearMap.baseChange_comp]
  congr 1

omit [FiniteDimensional K V] [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldComapGradedEquiv_hodge (W : IncreasingFiltration K U)
    (F : DecreasingFiltration ℂ (Carrier (K:=K) U)) (e : V ≃ₗ[K] U) (n p : ℤ) :
    ((inducedFieldGradedHodge (W.comap e.toLinearMap e.injective)
      (F.comap (e.toLinearMap.baseChange ℂ) (e.baseChange K ℂ V U).injective) n).step p).map
        ((W.fieldComapGradedEquiv e n).toLinearMap.baseChange ℂ) =
      (inducedFieldGradedHodge W F n).step p := by
  let en := e.ofSubmodule' (W.step n)
  have he : (e.toLinearMap.baseChange ℂ).comp
      (((W.step n).comap e.toLinearMap).subtype.baseChange ℂ) =
    ((W.step n).subtype.baseChange ℂ).comp (en.toLinearMap.baseChange ℂ) := by
    simp only [← LinearMap.baseChange_comp]
    congr 1
  change ((((F.step p).comap (e.toLinearMap.baseChange ℂ)).comap
    (((W.step n).comap e.toLinearMap).subtype.baseChange ℂ)).map
      (fieldGradedProjection ((W.step n).comap e.toLinearMap)
        ((W.step (n-1)).comap e.toLinearMap))).map
          ((W.fieldComapGradedEquiv e n).toLinearMap.baseChange ℂ) =
      ((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
        (fieldGradedProjection (W.step n) (W.step (n-1)))
  rw [← Submodule.map_comp, fieldComapGradedEquiv_projection]
  change ((F.step p).comap (e.toLinearMap.baseChange ℂ) |>.comap
    (((W.step n).comap e.toLinearMap).subtype.baseChange ℂ)).map
      ((fieldGradedProjection (W.step n) (W.step (n-1))).comp (en.toLinearMap.baseChange ℂ)) = _
  rw [← Submodule.comap_comp, he, Submodule.comap_comp, Submodule.map_comp]
  have hs : Function.Surjective (en.toLinearMap.baseChange ℂ) := by
    simpa only [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_baseChange] using (en.baseChange K ℂ _ _).surjective
  rw [Submodule.map_comap_eq_of_surjective hs]

def FieldMixedHodgeStructure.transport (H : FieldMixedHodgeStructure K U) (e : V ≃ₗ[K] U) :
    FieldMixedHodgeStructure K V where
  weight := H.weight.comap e.toLinearMap e.injective
  hodge := H.hodge.comap (e.toLinearMap.baseChange ℂ) (e.baseChange K ℂ V U).injective
  graded_pure := by
    intro n
    apply FieldPureHodgeStructure.isRealPure_of_isFieldPure
    let T := (H.gradedPure n).transport (H.weight.fieldComapGradedEquiv e n)
    have hf : ∀ p, (inducedFieldGradedHodge (H.weight.comap e.toLinearMap e.injective)
        (H.hodge.comap (e.toLinearMap.baseChange ℂ) (e.baseChange K ℂ V U).injective) n).step p = T.hodge.step p := by
      intro p
      apply Submodule.map_injective_of_injective (H.weight.fieldComapGradedEquiv e n |>.baseChange K ℂ _ _).injective
      simp only [LinearEquiv.coe_baseChange]
      rw [fieldComapGradedEquiv_hodge]
      change _ = (((H.gradedPure n).hodge.step p).comap
        ((H.weight.fieldComapGradedEquiv e n).toLinearMap.baseChange ℂ)).map
          ((H.weight.fieldComapGradedEquiv e n).toLinearMap.baseChange ℂ)
      have hs : Function.Surjective ((H.weight.fieldComapGradedEquiv e n).toLinearMap.baseChange ℂ) := by
        simpa only [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_baseChange] using (H.weight.fieldComapGradedEquiv e n |>.baseChange K ℂ _ _).surjective
      rw [Submodule.map_comap_eq_of_surjective hs]
      rfl
    intro p

    rw [hf p, hf (n-p+1)]
    exact T.opposed p

end Transport

section TransportMorphisms
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

omit [FiniteDimensional K V] [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_baseChange_comap_equiv (P : Submodule K U) (e : V ≃ₗ[K] U) :
    (P.comap e.toLinearMap).baseChange ℂ =
      (P.baseChange ℂ).comap (e.toLinearMap.baseChange ℂ) := by
  have hp : P.comap e.toLinearMap = P.map e.symm.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  rw [hp, baseChange_map]
  have he : e.symm.toLinearMap.baseChange ℂ = (e.baseChange K ℂ V U).symm.toLinearMap := by
    rw [← LinearEquiv.baseChange_symm]
    exact (LinearEquiv.coe_baseChange K ℂ U V e.symm).symm
  rw [he, Submodule.map_equiv_eq_comap_symm]
  simp only [LinearEquiv.symm_symm, LinearEquiv.coe_baseChange]

omit [FiniteDimensional K V] [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_mem_of_one_tmul_mem (P : Submodule K V) (x : V)
    (hx : (1 : ℂ) ⊗ₜ[K] x ∈ P.baseChange ℂ) : x ∈ P := by
  have hz : (P.mkQ.baseChange ℂ) ((1 : ℂ) ⊗ₜ[K] x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [field_quotient_projection_kernel]
    exact hx
  rw [LinearMap.baseChange_tmul] at hz
  have he : P.mkQ x = 0 := (Module.FaithfullyFlat.one_tmul_eq_zero_iff K _ (A := ℂ) (P.mkQ x)).mp hz
  exact (Submodule.Quotient.mk_eq_zero P).mp he

def FieldMixedHodgeStructure.transportMap (H : FieldMixedHodgeStructure K U) (e : V ≃ₗ[K] U) :
    FieldMixedHodgeMorphism (H.transport e) H where
  linear := e.toLinearMap
  weight_preserves := by
    intro n
    rintro x ⟨y, hy, rfl⟩
    exact hy
  hodge_preserves := by
    intro p
    rintro x ⟨y, hy, rfl⟩
    exact hy

def FieldMixedHodgeStructure.transportInv (H : FieldMixedHodgeStructure K U) (e : V ≃ₗ[K] U) :
    FieldMixedHodgeMorphism H (H.transport e) where
  linear := e.symm.toLinearMap
  weight_preserves := by
    intro n
    rintro x ⟨y, hy, rfl⟩
    change e (e.symm y) ∈ H.weight.step n
    change y ∈ H.weight.step n at hy
    simpa only [LinearEquiv.apply_symm_apply] using hy
  hodge_preserves := by
    intro p
    rintro x ⟨y, hy, rfl⟩
    change e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ y) ∈ H.hodge.step p
    have he : (e.toLinearMap.baseChange ℂ).comp (e.symm.toLinearMap.baseChange ℂ) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp]
      have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext; simp
      rw [h, LinearMap.baseChange_id]
    change ((e.toLinearMap.baseChange ℂ).comp (e.symm.toLinearMap.baseChange ℂ)) y ∈ _
    rw [he]
    exact hy

end TransportMorphisms
end CodexAIGC.MixedHodge