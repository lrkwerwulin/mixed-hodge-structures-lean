import CodexAIGCMixedDual
import CodexAIGCIsomorphisms
import CodexAIGCMixedHomFiltrationHelpers

/-! Actual rational Hom mixed structures and their evaluation. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification

section Transport
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

def IncreasingFiltration.comapGradedEquiv (W : IncreasingFiltration ℚ U)
    (e : V ≃ₗ[ℚ] U) (n : ℤ) :
    (W.comap e.toLinearMap e.injective).Graded n ≃ₗ[ℚ] W.Graded n := by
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

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
theorem comapGradedEquiv_projection (W : IncreasingFiltration ℚ U)
    (e : V ≃ₗ[ℚ] U) (n : ℤ) :
    ((W.comapGradedEquiv e n).toLinearMap.baseChange ℂ).comp
      (complexGradedProjection ((W.step n).comap e.toLinearMap)
        ((W.step (n-1)).comap e.toLinearMap)) =
    (complexGradedProjection (W.step n) (W.step (n-1))).comp
      ((e.ofSubmodule' (W.step n)).toLinearMap.baseChange ℂ) := by
  simp only [complexGradedProjection_eq_baseChange, ← LinearMap.baseChange_comp]
  congr 1

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
theorem comapGradedEquiv_hodge (W : IncreasingFiltration ℚ U)
    (F : DecreasingFiltration ℂ (Carrier U)) (e : V ≃ₗ[ℚ] U) (n p : ℤ) :
    ((inducedGradedHodge (W.comap e.toLinearMap e.injective)
      (F.comap (e.toLinearMap.baseChange ℂ) (e.baseChange ℚ ℂ V U).injective) n).step p).map
        ((W.comapGradedEquiv e n).toLinearMap.baseChange ℂ) =
      (inducedGradedHodge W F n).step p := by
  let en := e.ofSubmodule' (W.step n)
  have he : (e.toLinearMap.baseChange ℂ).comp
      (((W.step n).comap e.toLinearMap).subtype.baseChange ℂ) =
    ((W.step n).subtype.baseChange ℂ).comp (en.toLinearMap.baseChange ℂ) := by
    simp only [← LinearMap.baseChange_comp]
    congr 1
  change ((((F.step p).comap (e.toLinearMap.baseChange ℂ)).comap
    (((W.step n).comap e.toLinearMap).subtype.baseChange ℂ)).map
      (complexGradedProjection ((W.step n).comap e.toLinearMap)
        ((W.step (n-1)).comap e.toLinearMap))).map
          ((W.comapGradedEquiv e n).toLinearMap.baseChange ℂ) =
      ((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
        (complexGradedProjection (W.step n) (W.step (n-1)))
  rw [← Submodule.map_comp, comapGradedEquiv_projection]
  change ((F.step p).comap (e.toLinearMap.baseChange ℂ) |>.comap
    (((W.step n).comap e.toLinearMap).subtype.baseChange ℂ)).map
      ((complexGradedProjection (W.step n) (W.step (n-1))).comp (en.toLinearMap.baseChange ℂ)) = _
  rw [← Submodule.comap_comp, he, Submodule.comap_comp, Submodule.map_comp]
  have hs : Function.Surjective (en.toLinearMap.baseChange ℂ) := by
    simpa only [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_baseChange] using (en.baseChange ℚ ℂ _ _).surjective
  rw [Submodule.map_comap_eq_of_surjective hs]

def MixedHodgeStructure.transport (H : MixedHodgeStructure U) (e : V ≃ₗ[ℚ] U) :
    MixedHodgeStructure V where
  weight := H.weight.comap e.toLinearMap e.injective
  hodge := H.hodge.comap (e.toLinearMap.baseChange ℂ) (e.baseChange ℚ ℂ V U).injective
  graded_pure := by
    intro n
    let T := (H.graded n).transport (H.weight.comapGradedEquiv e n)
    have hf : ∀ p, (inducedGradedHodge (H.weight.comap e.toLinearMap e.injective)
        (H.hodge.comap (e.toLinearMap.baseChange ℂ) (e.baseChange ℚ ℂ V U).injective) n).step p = T.hodge.step p := by
      intro p
      apply Submodule.map_injective_of_injective (H.weight.comapGradedEquiv e n |>.baseChange ℚ ℂ _ _).injective
      simp only [LinearEquiv.coe_baseChange]
      rw [comapGradedEquiv_hodge]
      change _ = (((H.graded n).hodge.step p).comap
        ((H.weight.comapGradedEquiv e n).toLinearMap.baseChange ℂ)).map
          ((H.weight.comapGradedEquiv e n).toLinearMap.baseChange ℂ)
      have hs : Function.Surjective ((H.weight.comapGradedEquiv e n).toLinearMap.baseChange ℂ) := by
        simpa only [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_baseChange] using (H.weight.comapGradedEquiv e n |>.baseChange ℚ ℂ _ _).surjective
      rw [Submodule.map_comap_eq_of_surjective hs]
      rfl
    intro p
    change IsCompl _ (conjSubmodule _)
    rw [hf p, hf (n-p+1)]
    exact T.opposed p

end Transport

section TransportMorphisms
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
theorem baseChange_comap_equiv (P : Submodule ℚ U) (e : V ≃ₗ[ℚ] U) :
    (P.comap e.toLinearMap).baseChange ℂ =
      (P.baseChange ℂ).comap (e.toLinearMap.baseChange ℂ) := by
  have hp : P.comap e.toLinearMap = P.map e.symm.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  rw [hp, baseChange_map]
  have he : e.symm.toLinearMap.baseChange ℂ = (e.baseChange ℚ ℂ V U).symm.toLinearMap := by
    rw [← LinearEquiv.baseChange_symm]
    exact (LinearEquiv.coe_baseChange ℚ ℂ U V e.symm).symm
  rw [he, Submodule.map_equiv_eq_comap_symm]
  simp only [LinearEquiv.symm_symm, LinearEquiv.coe_baseChange]

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
theorem rational_mem_of_one_tmul_mem (P : Submodule ℚ V) (x : V)
    (hx : (1 : ℂ) ⊗ₜ[ℚ] x ∈ P.baseChange ℂ) : x ∈ P := by
  have hz : (P.mkQ.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [rational_quotient_projection_kernel]
    exact hx
  rw [LinearMap.baseChange_tmul] at hz
  have he : P.mkQ x = 0 := (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ _ (A := ℂ) (P.mkQ x)).mp hz
  exact (Submodule.Quotient.mk_eq_zero P).mp he

def MixedHodgeStructure.transportMap (H : MixedHodgeStructure U) (e : V ≃ₗ[ℚ] U) :
    MixedHodgeMorphism (H.transport e) H where
  linear := e.toLinearMap
  weight_preserves := by
    intro n
    rintro x ⟨y, hy, rfl⟩
    exact hy
  hodge_preserves := by
    intro p
    rintro x ⟨y, hy, rfl⟩
    exact hy

def MixedHodgeStructure.transportInv (H : MixedHodgeStructure U) (e : V ≃ₗ[ℚ] U) :
    MixedHodgeMorphism H (H.transport e) where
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

section Hom
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

def tensorDualComplexEquiv :
    Carrier (Module.Dual ℚ V) ⊗[ℂ] Carrier U ≃ₗ[ℂ]
      Module.Dual ℂ (Carrier V) ⊗[ℂ] Carrier U :=
  TensorProduct.congr dualComplexificationEquiv (LinearEquiv.refl ℂ (Carrier U))

omit [FiniteDimensional ℚ U] in
theorem tensorDualHom_comparison (y : Carrier (Module.Dual ℚ V) ⊗[ℂ] Carrier U) :
    dualTensorHomEquiv ℂ (Carrier V) (Carrier U) (tensorDualComplexEquiv y) =
      homComplexification ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ
        (tensorComplexificationEquiv.symm y)) := by
  apply LinearMap.ext
  intro x
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [complexified_tensor_to_hom]
    rfl

omit [FiniteDimensional ℚ U] in
theorem tensorDualHom_inverse_comparison (a : Carrier (V →ₗ[ℚ] U)) :
    tensorDualComplexEquiv
      (tensorComplexificationEquiv ((dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ a)) =
        (dualTensorHomEquiv ℂ (Carrier V) (Carrier U)).symm (homComplexification a) := by
  apply (dualTensorHomEquiv ℂ (Carrier V) (Carrier U)).injective
  rw [LinearEquiv.apply_symm_apply, tensorDualHom_comparison,
    LinearEquiv.symm_apply_apply]
  have he : ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ).comp
      ((dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    have h : (dualTensorHomEquiv ℚ V U).toLinearMap.comp
        (dualTensorHomEquiv ℚ V U).symm.toLinearMap = LinearMap.id := by ext; simp
    rw [h, LinearMap.baseChange_id]
  change homComplexification
    ((((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ).comp
      ((dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ)) a) = _
  rw [he]
  rfl

omit [FiniteDimensional ℚ U] in
private theorem tensorDualHom_mem_of_actual (P : ℤ → Submodule ℂ (Carrier V))
    (Q : ℤ → Submodule ℂ (Carrier U)) (a : Carrier (V →ₗ[ℚ] U))
    (ht : (dualTensorHomEquiv ℂ (Carrier V) (Carrier U)).symm (homComplexification a) ∈
      ⨆ i : ℤ, tensorSubspace (P i).dualAnnihilator (Q i)) :
    (dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ a ∈
      (⨆ i : ℤ, tensorSubspace (rationalDualAnnihilator (P i)) (Q i)).map
        tensorComplexificationEquiv.symm.toLinearMap := by
  rw [← tensorDualHom_inverse_comparison] at ht
  have hl : (⨆ i : ℤ, tensorSubspace (P i).dualAnnihilator (Q i)).map
      (tensorDualComplexEquiv (V := V) (U := U)).symm.toLinearMap ≤
    ⨆ i : ℤ, tensorSubspace (rationalDualAnnihilator (P i)) (Q i) := by
    change (⨆ i : ℤ, tensorSubspace (P i).dualAnnihilator (Q i)).map
      (TensorProduct.map dualComplexificationEquiv.symm.toLinearMap
        (LinearMap.id : Carrier U →ₗ[ℂ] Carrier U)) ≤ _
    rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    refine (tensorSubspace_map_le_of_preserves (P i).dualAnnihilator (Q i)
      (rationalDualAnnihilator (P i)) (Q i) dualComplexificationEquiv.symm.toLinearMap
      LinearMap.id ?_ (by intro x hx; exact hx)).trans
        (le_iSup (fun j : ℤ => tensorSubspace (rationalDualAnnihilator (P j)) (Q j)) i)
    intro x hx
    change dualComplexificationEquiv (dualComplexificationEquiv.symm x) ∈ (P i).dualAnnihilator
    rw [LinearEquiv.apply_symm_apply]
    exact hx
  have hy := hl ⟨_, ht, (tensorDualComplexEquiv (V := V) (U := U)).symm_apply_apply _⟩
  exact ⟨_, hy, tensorComplexificationEquiv.symm_apply_apply _⟩

/-- Hom has the genuine rational space of rational linear maps as its carrier. -/
def MixedHodgeStructure.hom (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    MixedHodgeStructure (V →ₗ[ℚ] U) :=
  (H.dual.tensor G).transport (dualTensorHomEquiv ℚ V U).symm

@[simp] theorem MixedHodgeStructure.hom_weight_step_convolution (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (n : ℤ) :
    (H.hom G).weight.step n =
      (⨆ i : ℤ, tensorSubspace ((H.weight.step (-i-1)).dualAnnihilator)
        (G.weight.step (n-i))).comap (dualTensorHomEquiv ℚ V U).symm.toLinearMap := rfl

@[simp] theorem MixedHodgeStructure.hom_hodge_step_convolution (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (p : ℤ) :
    (H.hom G).hodge.step p =
      ((⨆ i : ℤ, tensorSubspace (rationalDualAnnihilator (H.hodge.step (1-i)))
        (G.hodge.step (p-i))).map tensorComplexificationEquiv.symm.toLinearMap).comap
          ((dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ) := rfl

theorem MixedHodgeStructure.hom_weight_complex_step (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (n : ℤ) :
    (H.hom G).weight.complexify.step n =
      ((⨆ i : ℤ, tensorSubspace
        (rationalDualAnnihilator (H.weight.complexify.step (-i-1)))
        (G.weight.complexify.step (n-i))).map tensorComplexificationEquiv.symm.toLinearMap).comap
          ((dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ) := by
  change (((H.dual.tensor G).weight.step n).comap
    (dualTensorHomEquiv ℚ V U).symm.toLinearMap).baseChange ℂ = _
  rw [baseChange_comap_equiv]
  change ((mixedTensorWeight H.dual G).complexify.step n).comap
    ((dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ) = _
  rw [mixedTensorWeight_complex_step]
  simp only [MixedHodgeStructure.dual, IncreasingFiltration.dualWeight_complex_step]

private theorem tensorHom_weight_map_le (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (r s : ℤ) (x : V) (hx : x ∈ H.weight.step s) :
    ((H.dual.tensor G).weight.step r).map (dualTensorHomEquiv ℚ V U).toLinearMap ≤
      (G.weight.step (r+s)).comap (LinearMap.applyₗ x) := by
  rw [MixedHodgeStructure.tensor_weight_step, Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
  change dualTensorHomEquiv ℚ V U (TensorProduct.mapIncl _ _ u) x ∈ G.weight.step (r+s)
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

private theorem tensorHom_hodge_map_le (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (r s : ℤ) (x : Carrier V) (hx : x ∈ H.hodge.step s) :
    ((H.dual.tensor G).hodge.step r).map ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ) ≤
      (G.hodge.step (r+s)).comap ((LinearMap.applyₗ x).comp homComplexification) := by
  rw [MixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp, Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
  change homComplexification ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ
    (tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u))) x ∈ G.hodge.step (r+s)
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ ha hb
  | tmul a b =>
    change homComplexification ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ
      (tensorComplexificationEquiv.symm (a.val ⊗ₜ[ℂ] b.val))) x ∈ _
    rw [complexified_tensor_to_hom]
    by_cases hi : 0 < i + s
    · have ha : a.val ∈ rationalDualAnnihilator (H.hodge.step (1-i)) := a.property
      have hz := (mem_rationalDualAnnihilator _ _).mp ha x (H.hodge.antitone (by omega) hx)
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (G.hodge.antitone (by omega) b.property)

theorem MixedHodgeStructure.hom_weight_evaluation (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r s : ℤ) {a : V →ₗ[ℚ] U} {x : V}
    (ha : a ∈ (H.hom G).weight.step r) (hx : x ∈ H.weight.step s) :
    a x ∈ G.weight.step (r+s) := by
  let e := dualTensorHomEquiv ℚ V U
  have ht : a ∈ ((H.dual.tensor G).weight.step r).map e.toLinearMap :=
    ⟨e.symm a, ha, e.apply_symm_apply a⟩
  exact tensorHom_weight_map_le H G r s x hx ht

theorem MixedHodgeStructure.hom_hodge_evaluation (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r s : ℤ) {a : Carrier (V →ₗ[ℚ] U)} {x : Carrier V}
    (ha : a ∈ (H.hom G).hodge.step r) (hx : x ∈ H.hodge.step s) :
    homComplexification a x ∈ G.hodge.step (r+s) := by
  let e := (dualTensorHomEquiv ℚ V U).baseChange ℚ ℂ _ _
  have ht : a ∈ ((H.dual.tensor G).hodge.step r).map e.toLinearMap := by
    refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
    change (dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ a ∈
      (H.dual.tensor G).hodge.step r at ha
    change e.symm a ∈ (H.dual.tensor G).hodge.step r
    simpa only [e, ← LinearEquiv.coe_toLinearMap, ← LinearEquiv.baseChange_symm,
      LinearEquiv.coe_baseChange] using ha
  have he : e.toLinearMap = (dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ :=
    LinearEquiv.coe_baseChange ℚ ℂ _ _ _
  rw [he] at ht
  exact tensorHom_hodge_map_le H G r s x hx ht

theorem MixedHodgeStructure.hom_weight_complex_of_shift (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r : ℤ) (a : Carrier (V →ₗ[ℚ] U))
    (hf : ∀ s x, x ∈ H.weight.complexify.step s →
      homComplexification a x ∈ G.weight.complexify.step (s+r)) :
    a ∈ (H.hom G).weight.complexify.step r := by
  let A : ℤ × ℤ → Submodule ℂ (Carrier V) := fun i => H.deligneComponent i.1 i.2
  have hF : ∀ s, H.weight.complexify.step s =
      ⨆ i : ℤ × ℤ, ⨆ (_ : i.1+i.2 ≤ s), A i := by
    intro s
    simpa only [iSup_subtype] using H.deligne_weight_eq_iSup s
  have ht := tensorHom_increasing_reverse_internal A H.deligneComponents_isInternal
    (fun i => i.1+i.2) H.weight.complexify.step G.weight.complexify.step hF r
      (homComplexification a) hf
  rw [hom_weight_complex_step]
  exact tensorDualHom_mem_of_actual (fun i => H.weight.complexify.step (-i-1))
    (fun i => G.weight.complexify.step (r-i)) a ht

theorem MixedHodgeStructure.hom_weight_step_iff (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r : ℤ) (a : V →ₗ[ℚ] U) :
    a ∈ (H.hom G).weight.step r ↔ ∀ s x, x ∈ H.weight.step s →
      a x ∈ G.weight.step (s+r) := by
  constructor
  · intro ha s x hx
    simpa only [add_comm r s] using H.hom_weight_evaluation G r s ha hx
  · intro hf
    apply rational_mem_of_one_tmul_mem ((H.hom G).weight.step r) a
    apply H.hom_weight_complex_of_shift G r ((1 : ℂ) ⊗ₜ[ℚ] a)
    intro s x hx
    rw [homComplexification_tmul, one_smul]
    have hs : (H.weight.step s).map a ≤ G.weight.step (s+r) := by
      rintro y ⟨z, hz, rfl⟩
      exact hf s z hz
    have hc := Submodule.baseChange_mono ℂ hs
    rw [baseChange_map] at hc
    exact hc ⟨x, hx, rfl⟩

theorem MixedHodgeStructure.hom_hodge_step_iff (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r : ℤ) (a : Carrier (V →ₗ[ℚ] U)) :
    a ∈ (H.hom G).hodge.step r ↔ ∀ s x, x ∈ H.hodge.step s →
      homComplexification a x ∈ G.hodge.step (s+r) := by
  constructor
  · intro ha s x hx
    simpa only [add_comm r s] using H.hom_hodge_evaluation G r s ha hx
  · intro hf
    let A : ℤ × ℤ → Submodule ℂ (Carrier V) := fun i => H.deligneComponent i.1 i.2
    have hF : ∀ s, H.hodge.step s = ⨆ i : ℤ × ℤ, ⨆ (_ : s ≤ i.1), A i := by
      intro s
      simpa only [iSup_subtype] using H.deligne_hodge_eq_iSup s
    have ht := tensorHom_decreasing_reverse_internal A H.deligneComponents_isInternal
      (fun i => i.1) H.hodge.step G.hodge.step hF r (homComplexification a) hf
    rw [← tensorDualHom_inverse_comparison] at ht
    have hl : (⨆ i : ℤ, tensorSubspace (H.hodge.step (1-i)).dualAnnihilator
        (G.hodge.step (r-i))).map (tensorDualComplexEquiv (V := V) (U := U)).symm.toLinearMap ≤
      ⨆ i : ℤ, tensorSubspace (rationalDualAnnihilator (H.hodge.step (1-i)))
        (G.hodge.step (r-i)) := by
      change (⨆ i : ℤ, tensorSubspace (H.hodge.step (1-i)).dualAnnihilator
        (G.hodge.step (r-i))).map
          (TensorProduct.map dualComplexificationEquiv.symm.toLinearMap (LinearMap.id : Carrier U →ₗ[ℂ] Carrier U)) ≤ _
      rw [Submodule.map_iSup]
      refine iSup_le fun i => ?_
      refine (tensorSubspace_map_le_of_preserves (H.hodge.step (1-i)).dualAnnihilator
        (G.hodge.step (r-i)) (rationalDualAnnihilator (H.hodge.step (1-i)))
        (G.hodge.step (r-i)) dualComplexificationEquiv.symm.toLinearMap LinearMap.id
        ?_ (by intro x hx; exact hx)).trans (le_iSup
          (fun j : ℤ => tensorSubspace (rationalDualAnnihilator (H.hodge.step (1-j)))
            (G.hodge.step (r-j))) i)
      intro x hx
      change dualComplexificationEquiv (dualComplexificationEquiv.symm x) ∈ (H.hodge.step (1-i)).dualAnnihilator
      rw [LinearEquiv.apply_symm_apply]
      exact hx
    have hy := hl ⟨_, ht, (tensorDualComplexEquiv (V := V) (U := U)).symm_apply_apply _⟩
    change (dualTensorHomEquiv ℚ V U).symm.toLinearMap.baseChange ℂ a ∈
      (⨆ i : ℤ, tensorSubspace (rationalDualAnnihilator (H.hodge.step (1-i)))
        (G.hodge.step (r-i))).map tensorComplexificationEquiv.symm.toLinearMap
    exact ⟨_, hy, tensorComplexificationEquiv.symm_apply_apply _⟩

def MixedHodgeStructure.homWeightShiftSubmodule (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r : ℤ) : Submodule ℚ (V →ₗ[ℚ] U) where
  carrier := {a | ∀ s x, x ∈ H.weight.step s → a x ∈ G.weight.step (s+r)}
  zero_mem' := by intro s x hx; simp
  add_mem' := by
    intro a b ha hb s x hx
    exact Submodule.add_mem _ (ha s x hx) (hb s x hx)
  smul_mem' := by
    intro z a ha s x hx
    exact Submodule.smul_mem _ z (ha s x hx)

def MixedHodgeStructure.homHodgeShiftSubmodule (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r : ℤ) : Submodule ℂ (Carrier (V →ₗ[ℚ] U)) where
  carrier := {a | ∀ s x, x ∈ H.hodge.step s → homComplexification a x ∈ G.hodge.step (s+r)}
  zero_mem' := by intro s x hx; simp
  add_mem' := by
    intro a b ha hb s x hx
    simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ (ha s x hx) (hb s x hx)
  smul_mem' := by
    intro z a ha s x hx
    simpa only [map_smul, LinearMap.smul_apply] using Submodule.smul_mem _ z (ha s x hx)

theorem MixedHodgeStructure.hom_weight_step (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r : ℤ) :
    (H.hom G).weight.step r = H.homWeightShiftSubmodule G r := by
  ext a
  exact H.hom_weight_step_iff G r a

theorem MixedHodgeStructure.hom_hodge_step (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (r : ℤ) :
    (H.hom G).hodge.step r = H.homHodgeShiftSubmodule G r := by
  ext a
  exact H.hom_hodge_step_iff G r a

def MixedHodgeStructure.homEvaluation (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    MixedHodgeMorphism ((H.hom G).tensor H) G where
  linear := rationalHomEvaluation
  weight_preserves := by
    intro n
    rw [MixedHodgeStructure.tensor_weight_step, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
    change rationalHomEvaluation (TensorProduct.mapIncl _ _ u) ∈ G.weight.step n
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
    | tmul a b =>
      change a.val b.val ∈ G.weight.step n
      simpa only [add_sub_cancel] using H.hom_weight_evaluation G i (n-i) a.property b.property
  hodge_preserves := by
    intro p
    rw [MixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
    change rationalHomEvaluation.baseChange ℂ
      (tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u)) ∈ G.hodge.step p
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
    | tmul a b =>
      change rationalHomEvaluation.baseChange ℂ
        (tensorComplexificationEquiv.symm (a.val ⊗ₜ[ℂ] b.val)) ∈ G.hodge.step p
      rw [complexified_hom_evaluation]
      simpa only [add_sub_cancel] using H.hom_hodge_evaluation G i (p-i) a.property b.property

@[simp] theorem MixedHodgeStructure.homEvaluation_linear (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) : (H.homEvaluation G).linear = rationalHomEvaluation := rfl

end Hom

section HomLinearNaturality
variable {V U V' U' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V'] [Module ℚ V'] [AddCommGroup U'] [Module ℚ U']

def rationalHomMap (f : V' →ₗ[ℚ] V) (g : U →ₗ[ℚ] U') :
    (V →ₗ[ℚ] U) →ₗ[ℚ] (V' →ₗ[ℚ] U') where
  toFun a := g.comp (a.comp f)
  map_add' a b := by ext x; simp
  map_smul' z a := by ext x; simp

@[simp] theorem rationalHomMap_apply (f : V' →ₗ[ℚ] V) (g : U →ₗ[ℚ] U') (a : V →ₗ[ℚ] U) :
    rationalHomMap f g a = g.comp (a.comp f) := rfl

theorem homComplexification_homMap (f : V' →ₗ[ℚ] V) (g : U →ₗ[ℚ] U')
    (a : Carrier (V →ₗ[ℚ] U)) :
    homComplexification ((rationalHomMap f g).baseChange ℂ a) =
      (g.baseChange ℂ).comp ((homComplexification a).comp (f.baseChange ℂ)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.add_comp, LinearMap.comp_add]
  | tmul z a =>
    simp only [LinearMap.baseChange_tmul, homComplexification_tmul, rationalHomMap_apply,
      LinearMap.baseChange_comp, LinearMap.comp_smul, LinearMap.smul_comp]

end HomLinearNaturality

namespace MixedHodgeMorphism
variable {V U V' U' : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup U'] [Module ℚ U'] [FiniteDimensional ℚ U']
  {H : MixedHodgeStructure V} {G : MixedHodgeStructure U}
  {H' : MixedHodgeStructure V'} {G' : MixedHodgeStructure U'}

/-- Actual precomposition and postcomposition on rational Hom spaces. -/
def homMap (f : MixedHodgeMorphism H' H) (g : MixedHodgeMorphism G G') :
    MixedHodgeMorphism (H.hom G) (H'.hom G') where
  linear := rationalHomMap f.linear g.linear
  weight_preserves := by
    intro r
    rintro a ⟨b, hb, rfl⟩
    rw [MixedHodgeStructure.hom_weight_step_iff]
    intro s x hx
    exact g.weight_preserves (s+r) ⟨b (f.linear x),
      (H.hom_weight_step_iff G r b).mp hb s (f.linear x)
        (f.weight_preserves s ⟨x,hx,rfl⟩), rfl⟩
  hodge_preserves := by
    intro r
    rintro a ⟨b, hb, rfl⟩
    rw [MixedHodgeStructure.hom_hodge_step_iff]
    intro s x hx
    rw [homComplexification_homMap]
    exact g.hodge_preserves (s+r) ⟨homComplexification b (f.linear.baseChange ℂ x),
      (H.hom_hodge_step_iff G r b).mp hb s (f.linear.baseChange ℂ x)
        (f.hodge_preserves s ⟨x,hx,rfl⟩), rfl⟩

@[simp] theorem homMap_linear (f : MixedHodgeMorphism H' H) (g : MixedHodgeMorphism G G') :
    (homMap f g).linear = rationalHomMap f.linear g.linear := rfl

@[simp] theorem homMap_id (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    homMap (id H) (id G) = id (H.hom G) := by
  apply linear_ext
  apply LinearMap.ext
  intro a
  rfl

variable {V'' U'' : Type*} [AddCommGroup V''] [Module ℚ V''] [FiniteDimensional ℚ V'']
  [AddCommGroup U''] [Module ℚ U''] [FiniteDimensional ℚ U'']
  {H'' : MixedHodgeStructure V''} {G'' : MixedHodgeStructure U''}

@[simp] theorem homMap_comp (f : MixedHodgeMorphism H' H) (f' : MixedHodgeMorphism H'' H')
    (g : MixedHodgeMorphism G G') (g' : MixedHodgeMorphism G' G'') :
    homMap (f.comp f') (g'.comp g) = (homMap f' g').comp (homMap f g) := by
  apply linear_ext
  apply LinearMap.ext
  intro a
  rfl

end MixedHodgeMorphism
end CodexAIGC.MixedHodge
