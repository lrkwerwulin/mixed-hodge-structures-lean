import CodexAIGCFieldMixedTensorHelpers
import CodexAIGCFieldDeligneUniqueness
import CodexAIGCFieldMixedUniversal
noncomputable section
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace FieldTensor
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
private theorem tensor_sup_left {L M N : Type*} [Field L]
    [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
    (P P' : Submodule L M) (Q : Submodule L N) :
    tensorSubspace (P ⊔ P') Q=tensorSubspace P Q ⊔ tensorSubspace P' Q := by
  unfold tensorSubspace
  simp only [TensorProduct.range_mapIncl,Submodule.map₂_sup_left]
private theorem tensor_sup_right {L M N : Type*} [Field L]
    [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
    (P : Submodule L M) (Q Q' : Submodule L N) :
    tensorSubspace P (Q ⊔ Q')=tensorSubspace P Q ⊔ tensorSubspace P Q' := by
  unfold tensorSubspace
  simp only [TensorProduct.range_mapIncl,Submodule.map₂_sup_right]
section ScalarExtension
open FieldComplexification
variable {V U : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem tensor_baseChange_iSup {ι : Sort*} (P : ι → Submodule K V) :
    (⨆ i, P i).baseChange ℂ = ⨆ i, (P i).baseChange ℂ := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro x ⟨v, hv, rfl⟩
    change (1 : ℂ) ⊗ₜ[K] v ∈ ⨆ i, (P i).baseChange ℂ
    apply Submodule.iSup_induction P
      (motive := fun v => (1 : ℂ) ⊗ₜ[K] v ∈ ⨆ i, (P i).baseChange ℂ) hv
    · intro i v hv
      exact (le_iSup (fun i => (P i).baseChange ℂ) i)
        (Submodule.tmul_mem_baseChange_of_mem 1 hv)
    · simp
    · intro v w hv hw
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hv hw
  · exact iSup_le fun i => Submodule.baseChange_mono ℂ (le_iSup P i)


omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem tensorSubspace_baseChange (P : Submodule K V) (Q : Submodule K U) :
    (tensorSubspace P Q).baseChange ℂ =
      (tensorSubspace (P.baseChange ℂ) (Q.baseChange ℂ)).map
        tensorComplexificationEquiv.symm.toLinearMap := by
  let e : Carrier (K:=K) (P ⊗[K] Q) ≃ₗ[ℂ] (P.baseChange ℂ ⊗[ℂ] Q.baseChange ℂ) :=
    tensorComplexificationEquiv.trans (TensorProduct.congr
      (Submodule.toBaseChange.toLinearEquiv ℂ P)
      (Submodule.toBaseChange.toLinearEquiv ℂ Q))
  have hs : (TensorProduct.mapIncl P Q).baseChange ℂ =
      tensorComplexificationEquiv.symm.toLinearMap.comp
        ((TensorProduct.mapIncl (P.baseChange ℂ) (Q.baseChange ℂ)).comp e.toLinearMap) := by
    ext z p
    simp [e, TensorProduct.mapIncl]
  have hr : (tensorSubspace P Q).baseChange ℂ =
      LinearMap.range ((TensorProduct.mapIncl P Q).baseChange ℂ) := by
    rw [show tensorSubspace P Q =
      (⊤ : Submodule K (P ⊗[K] Q)).map (TensorProduct.mapIncl P Q) from
        (Submodule.map_top (TensorProduct.mapIncl P Q)).symm]
    rw [baseChange_map, Submodule.baseChange_top, Submodule.map_top]
  rw [hr, hs, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]
  rfl

private theorem tensor_conjugation_mem (P : Submodule ℂ (Carrier (K:=K) V))
    (Q : Submodule ℂ (Carrier (K:=K) U)) {x : Carrier (K:=K) V ⊗[ℂ] Carrier (K:=K) U}
    (hx : x ∈ tensorSubspace P Q) :
    tensorConjugation x ∈ tensorSubspace (conjSubmodule P) (conjSubmodule Q) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b =>
    have ha : conj a.val ∈ conjSubmodule P := (mem_conjSubmodule _ _).mpr (by simp)
    have hb : conj b.val ∈ conjSubmodule Q := (mem_conjSubmodule _ _).mpr (by simp)
    exact ⟨(⟨conj a.val, ha⟩ ⊗ₜ[ℂ] ⟨conj b.val, hb⟩), rfl⟩
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb

theorem tensorSubspace_conjugation (P : Submodule ℂ (Carrier (K:=K) V))
    (Q : Submodule ℂ (Carrier (K:=K) U)) :
    conjSubmodule ((tensorSubspace P Q).map tensorComplexificationEquiv.symm.toLinearMap) =
      (tensorSubspace (conjSubmodule P) (conjSubmodule Q)).map
        tensorComplexificationEquiv.symm.toLinearMap := by
  have hle : ∀ (A : Submodule ℂ (Carrier (K:=K) V)) (B : Submodule ℂ (Carrier (K:=K) U)),
      conjSubmodule ((tensorSubspace A B).map tensorComplexificationEquiv.symm.toLinearMap) ≤
        (tensorSubspace (conjSubmodule A) (conjSubmodule B)).map
          tensorComplexificationEquiv.symm.toLinearMap := by
    intro A B
    rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨tensorConjugation z, tensor_conjugation_mem A B hz, ?_⟩
    apply tensorComplexificationEquiv.injective
    change tensorComplexificationEquiv (tensorComplexificationEquiv.symm (tensorConjugation z)) =
      tensorComplexificationEquiv (conj (tensorComplexificationEquiv.symm z))
    rw [tensorComplexificationEquiv.apply_symm_apply, tensorComplexificationEquiv_conjugation,
      tensorComplexificationEquiv.apply_symm_apply]
  apply le_antisymm (hle P Q)
  have h := Submodule.map_mono (f := conj.toLinearMap) (hle (conjSubmodule P) (conjSubmodule Q))
  change conjSubmodule (conjSubmodule ((tensorSubspace (conjSubmodule P) (conjSubmodule Q)).map
    tensorComplexificationEquiv.symm.toLinearMap)) ≤
      conjSubmodule ((tensorSubspace (conjSubmodule (conjSubmodule P))
        (conjSubmodule (conjSubmodule Q))).map tensorComplexificationEquiv.symm.toLinearMap) at h
  simpa only [conjSubmodule_conjSubmodule] using h

end ScalarExtension

private theorem weightedSubfamilyImage_of_cutoffs {K M ι : Type*} [Field K]
    [AddCommGroup M] [Module K M] [DecidableEq ι]
    (A : ι → Submodule K M) (wt : ι → ℤ) (hA : DirectSum.IsInternal A)
    (n : ℤ) (s : Set ι) (P Q : Submodule K M)
    (hP : P=InternalWeightedFamily.cutoff A wt n)
    (hQ : Q=InternalWeightedFamily.cutoff A wt (n-1)) :
    ((⨆ i ∈ s,A i).comap P.subtype).map (gradedClass P Q) =
      ⨆ i : {i : ι // wt i=n},⨆ (_ : i.val∈s),
        ((A i.val).comap P.subtype).map (gradedClass P Q) := by
  subst P
  subst Q
  exact InternalWeightedFamily.gradedSubfamilyImage_eq A wt hA n s

private theorem weightedComponentsInternal_of_cutoffs {K M ι : Type*} [Field K]
    [AddCommGroup M] [Module K M] [DecidableEq ι]
    (A : ι → Submodule K M) (wt : ι → ℤ) (hA : DirectSum.IsInternal A)
    (n : ℤ) (P Q : Submodule K M)
    (hP : P=InternalWeightedFamily.cutoff A wt n)
    (hQ : Q=InternalWeightedFamily.cutoff A wt (n-1)) :
    DirectSum.IsInternal (fun i : {i : ι // wt i=n} =>
      ((A i.val).comap P.subtype).map (gradedClass P Q)) := by
  subst P
  subst Q
  exact InternalWeightedFamily.gradedComponents_isInternal A wt hA n

private theorem tensorSubspace_map_le {K M N M' N' : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    (P : Submodule K M) (Q : Submodule K N) (P' : Submodule K M') (Q' : Submodule K N')
    (f : M →ₗ[K] M') (g : N →ₗ[K] N') (hf : P.map f ≤ P') (hg : Q.map g ≤ Q') :
    (tensorSubspace P Q).map (TensorProduct.map f g) ≤ tensorSubspace P' Q' := by
  rw [tensorSubspace, ← LinearMap.range_comp, ← TensorProduct.map_comp]
  apply TensorProduct.range_map_mono
  · rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.range_subtype]
    exact hf
  · rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.range_subtype]
    exact hg

section MixedFiltrations
open FieldComplexification
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

def mixedTensorWeight (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) :
    IncreasingFiltration K (V ⊗[K] U) := H.weight.tensorConvolution G.weight

def mixedTensorHodge (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) :
    DecreasingFiltration ℂ (Carrier (K:=K) (V ⊗[K] U)) :=
  (H.hodge.tensorConvolution G.hodge).map tensorComplexificationEquiv.symm.toLinearMap
    tensorComplexificationEquiv.symm.surjective

@[simp] theorem mixedTensorWeight_step (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n : ℤ) : (mixedTensorWeight H G).step n =
      ⨆ i : ℤ, tensorSubspace (H.weight.step i) (G.weight.step (n-i)) := rfl

@[simp] theorem mixedTensorHodge_step (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (p : ℤ) : (mixedTensorHodge H G).step p =
      (⨆ i : ℤ, tensorSubspace (H.hodge.step i) (G.hodge.step (p-i))).map
        tensorComplexificationEquiv.symm.toLinearMap := rfl

theorem mixedTensorWeight_complex_step (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n : ℤ) : (mixedTensorWeight H G).fieldComplexify.step n =
      (⨆ i : ℤ, tensorSubspace (H.weight.fieldComplexify.step i)
        (G.weight.fieldComplexify.step (n-i))).map tensorComplexificationEquiv.symm.toLinearMap := by
  change (⨆ i : ℤ, tensorSubspace (H.weight.step i) (G.weight.step (n-i))).baseChange ℂ = _
  rw [tensor_baseChange_iSup]
  simp only [tensorSubspace_baseChange, Submodule.map_iSup]
  rfl

abbrev MixedTensorIndex := (ℤ × ℤ) × (ℤ × ℤ)

def mixedTensorPairComponent (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (i : MixedTensorIndex) : Submodule ℂ (Carrier (K:=K) (V ⊗[K] U)) :=
  (tensorSubspace (H.deligneComponent i.1.1 i.1.2) (G.deligneComponent i.2.1 i.2.2)).map
    tensorComplexificationEquiv.symm.toLinearMap

def mixedTensorPairWeight (i : MixedTensorIndex) : ℤ := i.1.1+i.1.2+i.2.1+i.2.2
def mixedTensorPairFirst (i : MixedTensorIndex) : ℤ := i.1.1+i.2.1
def mixedTensorPairReflect (i : MixedTensorIndex) : MixedTensorIndex :=
  ((i.1.2,i.1.1),(i.2.2,i.2.1))

@[simp] theorem mixedTensorPairReflect_reflect (i : MixedTensorIndex) :
    mixedTensorPairReflect (mixedTensorPairReflect i) = i := rfl

@[simp] theorem mixedTensorPairWeight_reflect (i : MixedTensorIndex) :
    mixedTensorPairWeight (mixedTensorPairReflect i) = mixedTensorPairWeight i := by
  dsimp [mixedTensorPairWeight, mixedTensorPairReflect]
  omega

theorem mixedTensorSubspace_le_weight (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (P : Submodule ℂ (Carrier (K:=K) V)) (Q : Submodule ℂ (Carrier (K:=K) U)) (a b n : ℤ)
    (hP : P ≤ H.weight.fieldComplexify.step a) (hQ : Q ≤ G.weight.fieldComplexify.step b)
    (hab : a+b ≤ n) : (tensorSubspace P Q).map tensorComplexificationEquiv.symm.toLinearMap ≤
      (mixedTensorWeight H G).fieldComplexify.step n := by
  rw [mixedTensorWeight_complex_step]
  have hQ' : Q ≤ G.weight.fieldComplexify.step (n-a) :=
    hQ.trans (G.weight.fieldComplexify.monotone (by omega))
  exact (Submodule.map_mono (tensorSubspace_mono hP hQ')).trans
    (Submodule.map_mono (le_iSup (fun i : ℤ => tensorSubspace
      (H.weight.fieldComplexify.step i) (G.weight.fieldComplexify.step (n-i))) a))

theorem mixedTensorPairComponent_le_weight (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (i : MixedTensorIndex) : mixedTensorPairComponent H G i ≤
      (mixedTensorWeight H G).fieldComplexify.step (mixedTensorPairWeight i) :=
  mixedTensorSubspace_le_weight H G _ _ _ _ _
    (H.deligneComponent_le_weight _ _) (G.deligneComponent_le_weight _ _)
      (by dsimp [mixedTensorPairWeight]; omega)

theorem mixedTensorPairComponent_conj_le (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (i : MixedTensorIndex) : conjSubmodule (mixedTensorPairComponent H G i) ≤
      mixedTensorPairComponent H G (mixedTensorPairReflect i) ⊔
        (mixedTensorWeight H G).fieldComplexify.step (mixedTensorPairWeight i-1) := by
  unfold mixedTensorPairComponent
  rw [tensorSubspace_conjugation]
  have h := Submodule.map_mono (f := tensorComplexificationEquiv.symm.toLinearMap)
    (tensorSubspace_mono (H.conj_deligneComponent_le_sup_two_lower i.1.2 i.1.1)
      (G.conj_deligneComponent_le_sup_two_lower i.2.2 i.2.1))
  refine h.trans ?_
  rw [tensor_sup_left, tensor_sup_right, tensor_sup_right, Submodule.map_sup,
    Submodule.map_sup, Submodule.map_sup]
  apply sup_le
  · apply sup_le
    · exact le_sup_left
    · exact (mixedTensorSubspace_le_weight H G _ _ _ _ _
        (H.deligneComponent_le_weight _ _) le_rfl
          (by dsimp [mixedTensorPairWeight]; omega)).trans le_sup_right
  · apply sup_le
    · exact (mixedTensorSubspace_le_weight H G _ _ _ _ _
        le_rfl (G.deligneComponent_le_weight _ _)
          (by dsimp [mixedTensorPairWeight]; omega)).trans le_sup_right
    · exact (mixedTensorSubspace_le_weight H G _ _ _ _ _ le_rfl le_rfl
        (by dsimp [mixedTensorPairWeight]; omega)).trans le_sup_right

theorem mixedTensorPairComponents_isInternal (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) :
    DirectSum.IsInternal (mixedTensorPairComponent H G) := by
  have h := tensorSubspaces_isInternal
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => G.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal G.deligneComponents_isInternal
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact LinearMap.iSupIndep_map tensorComplexificationEquiv.symm.toLinearMap
      tensorComplexificationEquiv.symm.injective h.submodule_iSupIndep
  · unfold mixedTensorPairComponent
    rw [← Submodule.map_iSup, h.submodule_iSup_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ tensorComplexificationEquiv.symm.surjective

theorem mixedTensorWeight_eq_iSup (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) (n : ℤ) :
    (mixedTensorWeight H G).fieldComplexify.step n =
      ⨆ i : {i : MixedTensorIndex // mixedTensorPairWeight i ≤ n}, mixedTensorPairComponent H G i.val := by
  rw [mixedTensorWeight_complex_step]
  apply le_antisymm
  · simp_rw [H.deligne_weight_eq_iSup, G.deligne_weight_eq_iSup,
      tensorSubspace_iSup_left, tensorSubspace_iSup_right, Submodule.map_iSup]
    refine iSup_le fun k => iSup_le fun i => iSup_le fun j => ?_
    exact le_iSup_of_le ⟨(i.val,j.val), by
      have := i.property; have := j.property
      dsimp [mixedTensorPairWeight]; omega⟩ le_rfl
  · refine iSup_le fun i => ?_
    let k := i.val.1.1+i.val.1.2
    have hH : H.deligneComponent i.val.1.1 i.val.1.2 ≤ H.weight.fieldComplexify.step k :=
      H.deligneComponent_le_weight _ _
    have hG : G.deligneComponent i.val.2.1 i.val.2.2 ≤ G.weight.fieldComplexify.step (n-k) :=
      (G.deligneComponent_le_weight _ _).trans (G.weight.fieldComplexify.monotone (by
        have := i.property; dsimp [mixedTensorPairWeight, k] at *; omega))
    unfold mixedTensorPairComponent
    exact (Submodule.map_mono (tensorSubspace_mono hH hG)).trans
      (Submodule.map_mono (le_iSup (fun i : ℤ => tensorSubspace
        (H.weight.fieldComplexify.step i) (G.weight.fieldComplexify.step (n-i))) k))

theorem mixedTensorHodge_eq_iSup (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) (p : ℤ) :
    (mixedTensorHodge H G).step p =
      ⨆ i : {i : MixedTensorIndex // p ≤ mixedTensorPairFirst i}, mixedTensorPairComponent H G i.val := by
  rw [mixedTensorHodge_step]
  apply le_antisymm
  · simp_rw [H.deligne_hodge_eq_iSup, G.deligne_hodge_eq_iSup,
      tensorSubspace_iSup_left, tensorSubspace_iSup_right, Submodule.map_iSup]
    refine iSup_le fun k => iSup_le fun i => iSup_le fun j => ?_
    exact le_iSup_of_le ⟨(i.val,j.val), by
      have := i.property; have := j.property
      dsimp [mixedTensorPairFirst]; omega⟩ le_rfl
  · refine iSup_le fun i => ?_
    let k := i.val.1.1
    have hH : H.deligneComponent i.val.1.1 i.val.1.2 ≤ H.hodge.step k :=
      H.deligneComponent_le_hodge _ _
    have hG : G.deligneComponent i.val.2.1 i.val.2.2 ≤ G.hodge.step (p-k) :=
      (G.deligneComponent_le_hodge _ _).trans (G.hodge.antitone (by
        have := i.property; dsimp [mixedTensorPairFirst, k] at *; omega))
    unfold mixedTensorPairComponent
    exact (Submodule.map_mono (tensorSubspace_mono hH hG)).trans
      (Submodule.map_mono (le_iSup (fun i : ℤ => tensorSubspace
        (H.hodge.step i) (G.hodge.step (p-i))) k))

def mixedTensorGradedComponent (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) (n : ℤ)
    (i : {i : MixedTensorIndex // mixedTensorPairWeight i=n}) :
    Submodule ℂ (Carrier (K:=K) ((mixedTensorWeight H G).Graded n)) :=
  ((mixedTensorPairComponent H G i.val).comap
    ((mixedTensorWeight H G).fieldComplexify.step n).subtype).map
      ((mixedTensorWeight H G).fieldExtensionProjection n)

omit [FiniteDimensional K V] in
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
private theorem ambient_graded_hodge_step (W : IncreasingFiltration K V)
    (F : DecreasingFiltration ℂ (Carrier (K:=K) V)) (n p : ℤ) :
    (inducedFieldGradedHodge W F n).step p =
      ((F.step p).comap (W.fieldComplexify.step n).subtype).map (W.fieldExtensionProjection n) := by
  ext x
  exact W.mem_field_extension_graded_hodge_iff F n p x

private theorem mixedTensorWeight_cutoff (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n : ℤ) : (mixedTensorWeight H G).fieldComplexify.step n =
      InternalWeightedFamily.cutoff (mixedTensorPairComponent H G) mixedTensorPairWeight n := by
  rw [mixedTensorWeight_eq_iSup]
  simp only [iSup_subtype, InternalWeightedFamily.cutoff]

set_option maxHeartbeats 800000 in
theorem mixedTensorGradedHodge_step (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n p : ℤ) :
    (inducedFieldGradedHodge (mixedTensorWeight H G) (mixedTensorHodge H G) n).step p =
      ⨆ i : {i : MixedTensorIndex // mixedTensorPairWeight i=n},
        ⨆ (_ : p ≤ mixedTensorPairFirst i.val), mixedTensorGradedComponent H G n i := by
  let W := mixedTensorWeight H G
  let C := mixedTensorPairComponent H G
  let P := W.fieldComplexify.step n
  let Q := W.fieldComplexify.step (n-1)
  let e := FieldAmbientGraded.ambientGradedComparison (W.step n) (W.step (n-1)) (W.predecessor_le n)
  have hF : (mixedTensorHodge H G).step p = ⨆ i ∈ {i | p ≤ mixedTensorPairFirst i}, C i := by
    rw [mixedTensorHodge_eq_iSup]
    simp only [iSup_subtype, Set.mem_setOf_eq]
    rfl
  have hs := weightedSubfamilyImage_of_cutoffs C mixedTensorPairWeight
    (mixedTensorPairComponents_isInternal H G) n {i | p ≤ mixedTensorPairFirst i}
      P Q (mixedTensorWeight_cutoff H G n) (mixedTensorWeight_cutoff H G (n-1))
  rw [ambient_graded_hodge_step]
  change (((mixedTensorHodge H G).step p).comap P.subtype).map
    (e.toLinearMap.comp (gradedClass P Q)) = _
  rw [Submodule.map_comp, hF, hs]
  simp only [Submodule.map_iSup, Set.mem_setOf_eq]
  congr 1
  funext i
  congr 1
  funext h
  change ((C i.val).comap P.subtype |>.map (gradedClass P Q)).map e.toLinearMap =
    ((C i.val).comap P.subtype).map (e.toLinearMap.comp (gradedClass P Q))
  exact (Submodule.map_comp _ _ _).symm

omit [FiniteDimensional K V] in
private theorem fieldExtensionProjection_conj (W : IncreasingFiltration K V) (n : ℤ)
    (x : W.fieldComplexify.step n) :
    W.fieldExtensionProjection n (FieldAmbientGraded.ambientNumeratorConj (W.step n) x) = conj (W.fieldExtensionProjection n x) :=
  FieldAmbientGraded.ambientGradedComparison_conjugation _ _ (W.predecessor_le n) (gradedClass _ _ x)

theorem mixedTensorGradedComponent_conj_le (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n : ℤ) (i : {i : MixedTensorIndex // mixedTensorPairWeight i=n}) :
    conjSubmodule (mixedTensorGradedComponent H G n i) ≤
      mixedTensorGradedComponent H G n ⟨mixedTensorPairReflect i.val, by simp [i.property]⟩ := by
  let W := mixedTensorWeight H G
  rintro z ⟨y, ⟨x, hx, rfl⟩, rfl⟩
  have hcx : conj x.val ∈ mixedTensorPairComponent H G (mixedTensorPairReflect i.val) ⊔
      W.fieldComplexify.step (n-1) := by
    have hc : conj x.val ∈ conjSubmodule (mixedTensorPairComponent H G i.val) :=
      (mem_conjSubmodule _ _).mpr (by simpa using hx)
    simpa only [i.property] using mixedTensorPairComponent_conj_le H G i.val hc
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hcx
  have haW : a ∈ W.fieldComplexify.step n := by
    have h := mixedTensorPairComponent_le_weight H G (mixedTensorPairReflect i.val) ha
    simpa only [mixedTensorPairWeight_reflect, i.property] using h
  let aW : W.fieldComplexify.step n := ⟨a, haW⟩
  refine ⟨aW, ha, ?_⟩
  change W.fieldExtensionProjection n aW = conj (W.fieldExtensionProjection n x)
  rw [← fieldExtensionProjection_conj W n x]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (W.fieldExtensionProjection_eq_zero n _).mpr
  change a - conj x.val ∈ W.fieldComplexify.step (n-1)
  rw [← hab]
  simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using (W.fieldComplexify.step (n-1)).neg_mem hb

theorem mixedTensorGradedComponent_conjugate (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n : ℤ) (i : {i : MixedTensorIndex // mixedTensorPairWeight i=n}) :
    conjSubmodule (mixedTensorGradedComponent H G n i) =
      mixedTensorGradedComponent H G n ⟨mixedTensorPairReflect i.val, by simp [i.property]⟩ := by
  apply le_antisymm (mixedTensorGradedComponent_conj_le H G n i)
  have h := Submodule.map_mono (f := conj.toLinearMap)
    (mixedTensorGradedComponent_conj_le H G n
      ⟨mixedTensorPairReflect i.val, by simp [i.property]⟩)
  change conjSubmodule (conjSubmodule (mixedTensorGradedComponent H G n
    ⟨mixedTensorPairReflect i.val, by simp [i.property]⟩)) ≤
      conjSubmodule (mixedTensorGradedComponent H G n
        ⟨mixedTensorPairReflect (mixedTensorPairReflect i.val), by simp [i.property]⟩) at h
  simpa only [conjSubmodule_conjSubmodule, mixedTensorPairReflect_reflect] using h

theorem mixedTensorGradedComponents_isInternal (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n : ℤ) : DirectSum.IsInternal (mixedTensorGradedComponent H G n) := by
  let W := mixedTensorWeight H G
  let C := mixedTensorPairComponent H G
  let P := W.fieldComplexify.step n
  let Q := W.fieldComplexify.step (n-1)
  let e : GradedQuotient P Q ≃ₗ[ℂ] Carrier (K:=K) (W.Graded n) :=
    FieldAmbientGraded.ambientGradedComparison (W.step n) (W.step (n-1)) (W.predecessor_le n)
  have h := weightedComponentsInternal_of_cutoffs C mixedTensorPairWeight
    (mixedTensorPairComponents_isInternal H G) n P Q
      (mixedTensorWeight_cutoff H G n) (mixedTensorWeight_cutoff H G (n-1))
  let B := fun i : {i : MixedTensorIndex // mixedTensorPairWeight i=n} =>
    ((C i.val).comap P.subtype).map (gradedClass P Q)
  have hm : DirectSum.IsInternal (fun i => (B i).map e.toLinearMap) := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact LinearMap.iSupIndep_map e.toLinearMap e.injective h.submodule_iSupIndep
    · rw [← Submodule.map_iSup, h.submodule_iSup_eq_top, Submodule.map_top]
      exact LinearMap.range_eq_top_of_surjective _ e.surjective
  have heq : mixedTensorGradedComponent H G n = fun i => (B i).map e.toLinearMap := by
    funext i
    change ((C i.val).comap P.subtype).map (e.toLinearMap.comp (gradedClass P Q)) = _
    exact Submodule.map_comp _ _ _
  rw [heq]
  exact hm

theorem mixedTensorConjGradedHodge_step (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n p : ℤ) :
    conjSubmodule ((inducedFieldGradedHodge (mixedTensorWeight H G) (mixedTensorHodge H G) n).step (n-p+1)) =
      ⨆ i : {i : MixedTensorIndex // mixedTensorPairWeight i=n},
        ⨆ (_ : mixedTensorPairFirst i.val < p), mixedTensorGradedComponent H G n i := by
  rw [mixedTensorGradedHodge_step, conjSubmodule_iSup]
  simp only [conjSubmodule_iSup]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    rw [mixedTensorGradedComponent_conjugate]
    refine le_iSup_of_le ⟨mixedTensorPairReflect i.val, by simp [i.property]⟩
      (le_iSup_of_le ?_ le_rfl)
    have hw := i.property
    dsimp [mixedTensorPairWeight, mixedTensorPairFirst, mixedTensorPairReflect] at *
    omega
  · refine iSup_le fun i => iSup_le fun hi => ?_
    have hr : n-p+1 ≤ mixedTensorPairFirst (mixedTensorPairReflect i.val) := by
      have hw := i.property
      dsimp [mixedTensorPairWeight, mixedTensorPairFirst, mixedTensorPairReflect] at *
      omega
    refine le_iSup_of_le ⟨mixedTensorPairReflect i.val, by simp [i.property]⟩
      (le_iSup_of_le hr ?_)
    rw [mixedTensorGradedComponent_conjugate]
    exact le_rfl


theorem mixedTensor_graded_pure (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U)
    (n : ℤ) : IsFieldPure n (inducedFieldGradedHodge (mixedTensorWeight H G) (mixedTensorHodge H G) n) := by
  intro p
  rw [mixedTensorGradedHodge_step, mixedTensorConjGradedHodge_step]
  simpa only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le] using
    splitFamily_isCompl (mixedTensorGradedComponent H G n)
      (mixedTensorGradedComponents_isInternal H G n) {i | p ≤ mixedTensorPairFirst i.val}


def _root_.CodexAIGC.MixedHodge.FieldMixedHodgeStructure.tensor (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) :
    FieldMixedHodgeStructure K (V ⊗[K] U) where
  weight := mixedTensorWeight H G
  hodge := mixedTensorHodge H G
  graded_pure := by
    intro n
    exact FieldPureHodgeStructure.isRealPure_of_isFieldPure _ (mixedTensor_graded_pure H G n)

@[simp] theorem _root_.CodexAIGC.MixedHodge.FieldMixedHodgeStructure.tensor_weight_step (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (n : ℤ) :
    (H.tensor G).weight.step n = ⨆ i : ℤ, tensorSubspace (H.weight.step i) (G.weight.step (n-i)) := rfl

@[simp] theorem _root_.CodexAIGC.MixedHodge.FieldMixedHodgeStructure.tensor_hodge_step (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) (p : ℤ) :
    (H.tensor G).hodge.step p =
      (⨆ i : ℤ, tensorSubspace (H.hodge.step i) (G.hodge.step (p-i))).map
        tensorComplexificationEquiv.symm.toLinearMap := rfl

end MixedFiltrations

end FieldTensor
open FieldTensor
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
section TensorMorphisms
open FieldComplexification
variable {V V' V'' U U' U'' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup V''] [Module K V''] [FiniteDimensional K V'']
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
  [AddCommGroup U''] [Module K U''] [FiniteDimensional K U'']

omit [FiniteDimensional K V] [FiniteDimensional K V']
  [FiniteDimensional K U] [FiniteDimensional K U'] in
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_tensorComplexification_map_naturality (f : V →ₗ[K] V') (g : U →ₗ[K] U') :
    ((TensorProduct.map f g).baseChange ℂ).comp
      (FieldTensor.tensorComplexificationEquiv (V := V) (U := U)).symm.toLinearMap =
    (FieldTensor.tensorComplexificationEquiv (V := V') (U := U')).symm.toLinearMap.comp
      (TensorProduct.map (f.baseChange ℂ) (g.baseChange ℂ)) := by
  ext v u
  simp

namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'} {H'' : FieldMixedHodgeStructure K V''}
  {G : FieldMixedHodgeStructure K U} {G' : FieldMixedHodgeStructure K U'} {G'' : FieldMixedHodgeStructure K U''}


def tensor (f : FieldMixedHodgeMorphism H H') (g : FieldMixedHodgeMorphism G G') :
    FieldMixedHodgeMorphism (H.tensor G) (H'.tensor G') where
  linear := TensorProduct.map f.linear g.linear
  weight_preserves := by
    intro n
    rw [FieldMixedHodgeStructure.tensor_weight_step, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    exact (tensorSubspace_map_le _ _ _ _ f.linear g.linear
      (f.weight_preserves i) (g.weight_preserves (n-i))).trans
        (le_iSup (fun i : ℤ => tensorSubspace (H'.weight.step i) (G'.weight.step (n-i))) i)
  hodge_preserves := by
    intro p
    rw [FieldMixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp,
      field_tensorComplexification_map_naturality, Submodule.map_comp,
      FieldMixedHodgeStructure.tensor_hodge_step]
    apply Submodule.map_mono
    rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    exact (tensorSubspace_map_le _ _ _ _ (f.linear.baseChange ℂ) (g.linear.baseChange ℂ)
      (f.hodge_preserves i) (g.hodge_preserves (p-i))).trans
        (le_iSup (fun i : ℤ => tensorSubspace (H'.hodge.step i) (G'.hodge.step (p-i))) i)

@[simp] theorem tensor_linear (f : FieldMixedHodgeMorphism H H') (g : FieldMixedHodgeMorphism G G') :
    (f.tensor g).linear = TensorProduct.map f.linear g.linear := rfl

@[simp] theorem tensor_tmul (f : FieldMixedHodgeMorphism H H') (g : FieldMixedHodgeMorphism G G')
    (v : V) (u : U) : (f.tensor g).linear (v ⊗ₜ[K] u) = f.linear v ⊗ₜ[K] g.linear u := rfl

@[simp] theorem tensor_id (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) :
    (id H).tensor (id G) = id (H.tensor G) := by
  apply linear_ext
  ext v u
  rfl

@[simp] theorem tensor_comp (f : FieldMixedHodgeMorphism H H') (g : FieldMixedHodgeMorphism G G')
    (f' : FieldMixedHodgeMorphism H' H'') (g' : FieldMixedHodgeMorphism G' G'') :
    (f'.comp f).tensor (g'.comp g) = (f'.tensor g').comp (f.tensor g) := by
  apply linear_ext
  exact TensorProduct.map_comp _ _ _ _

end FieldMixedHodgeMorphism
end TensorMorphisms
end CodexAIGC.MixedHodge
