import CodexAIGCPureTensor
import CodexAIGCPureTensorFiltration
import CodexAIGCMixedTensorGradedHelpers
import CodexAIGCMixedExtension
import CodexAIGCMixedUniversal
import CodexAIGCDeligneUniqueness

/-! Actual rational mixed tensor products and their convolution filtrations. -/
noncomputable section
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge

section Convolution
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

private theorem tensor_bot_left (Q : Submodule K N) :
    tensorSubspace (⊥ : Submodule K M) Q = ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨z, rfl⟩
  change TensorProduct.mapIncl (⊥ : Submodule K M) Q z = 0
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have ha : (a : M) = 0 := a.property
    simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.coe_subtype, ha, TensorProduct.zero_tmul]
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]

private theorem tensor_bot_right (P : Submodule K M) :
    tensorSubspace P (⊥ : Submodule K N) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨z, rfl⟩
  change TensorProduct.mapIncl P (⊥ : Submodule K N) z = 0
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hb : (b : N) = 0 := b.property
    simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.coe_subtype, hb, TensorProduct.tmul_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]

private theorem tensor_top_top :
    tensorSubspace (⊤ : Submodule K M) (⊤ : Submodule K N) = ⊤ := by
  apply top_unique
  intro x _
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b => exact ⟨(⟨a, trivial⟩ ⊗ₜ[K] ⟨b, trivial⟩), rfl⟩
  | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)

private theorem tensor_sup_left (P P' : Submodule K M) (Q : Submodule K N) :
    tensorSubspace (P ⊔ P') Q = tensorSubspace P Q ⊔ tensorSubspace P' Q := by
  unfold tensorSubspace
  simp only [TensorProduct.range_mapIncl, Submodule.map₂_sup_left]

private theorem tensor_sup_right (P : Submodule K M) (Q Q' : Submodule K N) :
    tensorSubspace P (Q ⊔ Q') = tensorSubspace P Q ⊔ tensorSubspace P Q' := by
  unfold tensorSubspace
  simp only [TensorProduct.range_mapIncl, Submodule.map₂_sup_right]

/-- Convolution of two bounded increasing filtrations on the actual tensor product. -/
def IncreasingFiltration.tensorConvolution
    (W : IncreasingFiltration K M) (Z : IncreasingFiltration K N) :
    IncreasingFiltration K (M ⊗[K] N) where
  step n := ⨆ i : ℤ, tensorSubspace (W.step i) (Z.step (n-i))
  monotone := by
    intro n m hnm
    refine iSup_le fun i => ?_
    have h : tensorSubspace (W.step i) (Z.step (n-i)) ≤
        tensorSubspace (W.step i) (Z.step (m-i)) :=
      TensorProduct.range_mapIncl_mono le_rfl (Z.monotone (by omega))
    exact h.trans (le_iSup (fun i : ℤ => tensorSubspace (W.step i) (Z.step (m-i))) i)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := W.bounded
    obtain ⟨c, d, hc, hd⟩ := Z.bounded
    refine ⟨a+c, b+d, ?_, ?_⟩
    · apply eq_bot_iff.mpr
      refine iSup_le fun i => ?_
      by_cases hi : i ≤ a
      · have hWi : W.step i = ⊥ := bot_unique (by rw [← ha]; exact W.monotone hi)
        rw [hWi, tensor_bot_left]
      · have hZi : Z.step (a+c-i) = ⊥ := bot_unique (by
          rw [← hc]
          exact Z.monotone (by omega))
        rw [hZi, tensor_bot_right]
    · apply top_unique
      have htop : tensorSubspace (W.step b) (Z.step (b+d-b)) = ⊤ := by
        rw [hb, show b+d-b=d by omega, hd, tensor_top_top]
      rw [← htop]
      exact le_iSup (fun i : ℤ => tensorSubspace (W.step i) (Z.step (b+d-i))) b

/-- Convolution of two bounded decreasing filtrations on the actual tensor product. -/
def DecreasingFiltration.tensorConvolution
    (F : DecreasingFiltration K M) (G : DecreasingFiltration K N) :
    DecreasingFiltration K (M ⊗[K] N) where
  step p := ⨆ i : ℤ, tensorSubspace (F.step i) (G.step (p-i))
  antitone := by
    intro p q hpq
    refine iSup_le fun i => ?_
    have h : tensorSubspace (F.step i) (G.step (q-i)) ≤
        tensorSubspace (F.step i) (G.step (p-i)) :=
      TensorProduct.range_mapIncl_mono le_rfl (G.antitone (by omega))
    exact h.trans (le_iSup (fun i : ℤ => tensorSubspace (F.step i) (G.step (p-i))) i)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := F.bounded
    obtain ⟨c, d, hc, hd⟩ := G.bounded
    refine ⟨a+c, b+d, ?_, ?_⟩
    · apply top_unique
      have htop : tensorSubspace (F.step a) (G.step (a+c-a)) = ⊤ := by
        rw [ha, show a+c-a=c by omega, hc, tensor_top_top]
      rw [← htop]
      exact le_iSup (fun i : ℤ => tensorSubspace (F.step i) (G.step (a+c-i))) a
    · apply eq_bot_iff.mpr
      refine iSup_le fun i => ?_
      by_cases hi : b ≤ i
      · have hFi : F.step i = ⊥ := bot_unique (by rw [← hb]; exact F.antitone hi)
        rw [hFi, tensor_bot_left]
      · have hGi : G.step (b+d-i) = ⊥ := bot_unique (by
          rw [← hd]
          exact G.antitone (by omega))
        rw [hGi, tensor_bot_right]

end Convolution

section ScalarExtension
open Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]

theorem tensor_baseChange_iSup {ι : Sort*} (P : ι → Submodule ℚ V) :
    (⨆ i, P i).baseChange ℂ = ⨆ i, (P i).baseChange ℂ := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro x ⟨v, hv, rfl⟩
    change (1 : ℂ) ⊗ₜ[ℚ] v ∈ ⨆ i, (P i).baseChange ℂ
    apply Submodule.iSup_induction P
      (motive := fun v => (1 : ℂ) ⊗ₜ[ℚ] v ∈ ⨆ i, (P i).baseChange ℂ) hv
    · intro i v hv
      exact (le_iSup (fun i => (P i).baseChange ℂ) i)
        (Submodule.tmul_mem_baseChange_of_mem 1 hv)
    · simp
    · intro v w hv hw
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hv hw
  · exact iSup_le fun i => Submodule.baseChange_mono ℂ (le_iSup P i)

/-- Scalar extension identifies the actual rational tensor subspace with the
tensor subspace of the two actual scalar-extended subspaces. -/
theorem tensorSubspace_baseChange (P : Submodule ℚ V) (Q : Submodule ℚ U) :
    (tensorSubspace P Q).baseChange ℂ =
      (tensorSubspace (P.baseChange ℂ) (Q.baseChange ℂ)).map
        tensorComplexificationEquiv.symm.toLinearMap := by
  let e : Carrier (P ⊗[ℚ] Q) ≃ₗ[ℂ] (P.baseChange ℂ ⊗[ℂ] Q.baseChange ℂ) :=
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
      (⊤ : Submodule ℚ (P ⊗[ℚ] Q)).map (TensorProduct.mapIncl P Q) from
        (Submodule.map_top (TensorProduct.mapIncl P Q)).symm]
    rw [baseChange_map, Submodule.baseChange_top, Submodule.map_top]
  rw [hr, hs, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]
  rfl

private theorem tensor_conjugation_mem (P : Submodule ℂ (Carrier V))
    (Q : Submodule ℂ (Carrier U)) {x : Carrier V ⊗[ℂ] Carrier U}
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

theorem tensorSubspace_conjugation (P : Submodule ℂ (Carrier V))
    (Q : Submodule ℂ (Carrier U)) :
    conjSubmodule ((tensorSubspace P Q).map tensorComplexificationEquiv.symm.toLinearMap) =
      (tensorSubspace (conjSubmodule P) (conjSubmodule Q)).map
        tensorComplexificationEquiv.symm.toLinearMap := by
  have hle : ∀ (A : Submodule ℂ (Carrier V)) (B : Submodule ℂ (Carrier U)),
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
open Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

def mixedTensorWeight (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    IncreasingFiltration ℚ (V ⊗[ℚ] U) := H.weight.tensorConvolution G.weight

def mixedTensorHodge (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    DecreasingFiltration ℂ (Carrier (V ⊗[ℚ] U)) :=
  (H.hodge.tensorConvolution G.hodge).map tensorComplexificationEquiv.symm.toLinearMap
    tensorComplexificationEquiv.symm.surjective

@[simp] theorem mixedTensorWeight_step (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (n : ℤ) : (mixedTensorWeight H G).step n =
      ⨆ i : ℤ, tensorSubspace (H.weight.step i) (G.weight.step (n-i)) := rfl

@[simp] theorem mixedTensorHodge_step (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (p : ℤ) : (mixedTensorHodge H G).step p =
      (⨆ i : ℤ, tensorSubspace (H.hodge.step i) (G.hodge.step (p-i))).map
        tensorComplexificationEquiv.symm.toLinearMap := rfl

theorem mixedTensorWeight_complex_step (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (n : ℤ) : (mixedTensorWeight H G).complexify.step n =
      (⨆ i : ℤ, tensorSubspace (H.weight.complexify.step i)
        (G.weight.complexify.step (n-i))).map tensorComplexificationEquiv.symm.toLinearMap := by
  change (⨆ i : ℤ, tensorSubspace (H.weight.step i) (G.weight.step (n-i))).baseChange ℂ = _
  rw [tensor_baseChange_iSup]
  simp only [tensorSubspace_baseChange, Submodule.map_iSup]
  rfl

abbrev MixedTensorIndex := (ℤ × ℤ) × (ℤ × ℤ)

def mixedTensorPairComponent (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (i : MixedTensorIndex) : Submodule ℂ (Carrier (V ⊗[ℚ] U)) :=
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

theorem mixedTensorSubspace_le_weight (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (P : Submodule ℂ (Carrier V)) (Q : Submodule ℂ (Carrier U)) (a b n : ℤ)
    (hP : P ≤ H.weight.complexify.step a) (hQ : Q ≤ G.weight.complexify.step b)
    (hab : a+b ≤ n) : (tensorSubspace P Q).map tensorComplexificationEquiv.symm.toLinearMap ≤
      (mixedTensorWeight H G).complexify.step n := by
  rw [mixedTensorWeight_complex_step]
  have hQ' : Q ≤ G.weight.complexify.step (n-a) :=
    hQ.trans (G.weight.complexify.monotone (by omega))
  exact (Submodule.map_mono (tensorSubspace_mono hP hQ')).trans
    (Submodule.map_mono (le_iSup (fun i : ℤ => tensorSubspace
      (H.weight.complexify.step i) (G.weight.complexify.step (n-i))) a))

theorem mixedTensorPairComponent_le_weight (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (i : MixedTensorIndex) : mixedTensorPairComponent H G i ≤
      (mixedTensorWeight H G).complexify.step (mixedTensorPairWeight i) :=
  mixedTensorSubspace_le_weight H G _ _ _ _ _
    (H.deligneComponent_le_weight _ _) (G.deligneComponent_le_weight _ _)
      (by dsimp [mixedTensorPairWeight]; omega)

theorem mixedTensorPairComponent_conj_le (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (i : MixedTensorIndex) : conjSubmodule (mixedTensorPairComponent H G i) ≤
      mixedTensorPairComponent H G (mixedTensorPairReflect i) ⊔
        (mixedTensorWeight H G).complexify.step (mixedTensorPairWeight i-1) := by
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

theorem mixedTensorPairComponents_isInternal (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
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

theorem mixedTensorWeight_eq_iSup (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (n : ℤ) :
    (mixedTensorWeight H G).complexify.step n =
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
    have hH : H.deligneComponent i.val.1.1 i.val.1.2 ≤ H.weight.complexify.step k :=
      H.deligneComponent_le_weight _ _
    have hG : G.deligneComponent i.val.2.1 i.val.2.2 ≤ G.weight.complexify.step (n-k) :=
      (G.deligneComponent_le_weight _ _).trans (G.weight.complexify.monotone (by
        have := i.property; dsimp [mixedTensorPairWeight, k] at *; omega))
    unfold mixedTensorPairComponent
    exact (Submodule.map_mono (tensorSubspace_mono hH hG)).trans
      (Submodule.map_mono (le_iSup (fun i : ℤ => tensorSubspace
        (H.weight.complexify.step i) (G.weight.complexify.step (n-i))) k))

theorem mixedTensorHodge_eq_iSup (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (p : ℤ) :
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

def mixedTensorGradedComponent (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (n : ℤ)
    (i : {i : MixedTensorIndex // mixedTensorPairWeight i=n}) :
    Submodule ℂ (Carrier ((mixedTensorWeight H G).Graded n)) :=
  ((mixedTensorPairComponent H G i.val).comap
    ((mixedTensorWeight H G).complexify.step n).subtype).map
      ((mixedTensorWeight H G).extensionProjection n)

omit [FiniteDimensional ℚ V] in
private theorem ambient_graded_hodge_step (W : IncreasingFiltration ℚ V)
    (F : DecreasingFiltration ℂ (Carrier V)) (n p : ℤ) :
    (inducedGradedHodge W F n).step p =
      ((F.step p).comap (W.complexify.step n).subtype).map (W.extensionProjection n) := by
  ext x
  exact W.mem_extension_graded_hodge_iff F n p x

private theorem mixedTensorWeight_cutoff (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (n : ℤ) : (mixedTensorWeight H G).complexify.step n =
      InternalWeightedFamily.cutoff (mixedTensorPairComponent H G) mixedTensorPairWeight n := by
  rw [mixedTensorWeight_eq_iSup]
  simp only [iSup_subtype, InternalWeightedFamily.cutoff]

set_option maxHeartbeats 800000 in
theorem mixedTensorGradedHodge_step (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (n p : ℤ) :
    (inducedGradedHodge (mixedTensorWeight H G) (mixedTensorHodge H G) n).step p =
      ⨆ i : {i : MixedTensorIndex // mixedTensorPairWeight i=n},
        ⨆ (_ : p ≤ mixedTensorPairFirst i.val), mixedTensorGradedComponent H G n i := by
  let W := mixedTensorWeight H G
  let C := mixedTensorPairComponent H G
  let P := W.complexify.step n
  let Q := W.complexify.step (n-1)
  let e := ambientGradedComparison (W.step n) (W.step (n-1)) (W.predecessor_le n)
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

omit [FiniteDimensional ℚ V] in
private theorem extensionProjection_conj (W : IncreasingFiltration ℚ V) (n : ℤ)
    (x : W.complexify.step n) :
    W.extensionProjection n (ambientNumeratorConj (W.step n) x) = conj (W.extensionProjection n x) :=
  ambientGradedComparison_conjugation _ _ (W.predecessor_le n) (gradedClass _ _ x)

theorem mixedTensorGradedComponent_conj_le (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (n : ℤ) (i : {i : MixedTensorIndex // mixedTensorPairWeight i=n}) :
    conjSubmodule (mixedTensorGradedComponent H G n i) ≤
      mixedTensorGradedComponent H G n ⟨mixedTensorPairReflect i.val, by simp [i.property]⟩ := by
  let W := mixedTensorWeight H G
  rintro z ⟨y, ⟨x, hx, rfl⟩, rfl⟩
  have hcx : conj x.val ∈ mixedTensorPairComponent H G (mixedTensorPairReflect i.val) ⊔
      W.complexify.step (n-1) := by
    have hc : conj x.val ∈ conjSubmodule (mixedTensorPairComponent H G i.val) :=
      (mem_conjSubmodule _ _).mpr (by simpa using hx)
    simpa only [i.property] using mixedTensorPairComponent_conj_le H G i.val hc
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hcx
  have haW : a ∈ W.complexify.step n := by
    have h := mixedTensorPairComponent_le_weight H G (mixedTensorPairReflect i.val) ha
    simpa only [mixedTensorPairWeight_reflect, i.property] using h
  let aW : W.complexify.step n := ⟨a, haW⟩
  refine ⟨aW, ha, ?_⟩
  change W.extensionProjection n aW = conj (W.extensionProjection n x)
  rw [← extensionProjection_conj W n x]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (W.extensionProjection_eq_zero n _).mpr
  change a - conj x.val ∈ W.complexify.step (n-1)
  rw [← hab]
  simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using (W.complexify.step (n-1)).neg_mem hb

theorem mixedTensorGradedComponent_conjugate (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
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

theorem mixedTensorGradedComponents_isInternal (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (n : ℤ) : DirectSum.IsInternal (mixedTensorGradedComponent H G n) := by
  let W := mixedTensorWeight H G
  let C := mixedTensorPairComponent H G
  let P := W.complexify.step n
  let Q := W.complexify.step (n-1)
  let e : GradedQuotient P Q ≃ₗ[ℂ] Carrier (W.Graded n) :=
    ambientGradedComparison (W.step n) (W.step (n-1)) (W.predecessor_le n)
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

theorem mixedTensorConjGradedHodge_step (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (n p : ℤ) :
    conjSubmodule ((inducedGradedHodge (mixedTensorWeight H G) (mixedTensorHodge H G) n).step (n-p+1)) =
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

/-- Purity of each actual rational tensor graded piece follows from the tensor
Deligne family, its actual convolution filtrations, and conjugation modulo lower weights. -/
theorem mixedTensor_graded_pure (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (n : ℤ) : IsPure n (inducedGradedHodge (mixedTensorWeight H G) (mixedTensorHodge H G) n) := by
  intro p
  rw [mixedTensorGradedHodge_step, mixedTensorConjGradedHodge_step]
  simpa only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le] using
    splitFamily_isCompl (mixedTensorGradedComponent H G n)
      (mixedTensorGradedComponents_isInternal H G n) {i | p ≤ mixedTensorPairFirst i.val}

/-- The actual rational mixed tensor product, with derived graded purity. -/
def MixedHodgeStructure.tensor (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    MixedHodgeStructure (V ⊗[ℚ] U) where
  weight := mixedTensorWeight H G
  hodge := mixedTensorHodge H G
  graded_pure := mixedTensor_graded_pure H G

@[simp] theorem MixedHodgeStructure.tensor_weight_step (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (n : ℤ) :
    (H.tensor G).weight.step n = ⨆ i : ℤ, tensorSubspace (H.weight.step i) (G.weight.step (n-i)) := rfl

@[simp] theorem MixedHodgeStructure.tensor_hodge_step (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (p : ℤ) :
    (H.tensor G).hodge.step p =
      (⨆ i : ℤ, tensorSubspace (H.hodge.step i) (G.hodge.step (p-i))).map
        tensorComplexificationEquiv.symm.toLinearMap := rfl

end MixedFiltrations

section TensorMorphisms
open Complexification
variable {V V' V'' U U' U'' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup V''] [Module ℚ V''] [FiniteDimensional ℚ V'']
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup U'] [Module ℚ U'] [FiniteDimensional ℚ U']
  [AddCommGroup U''] [Module ℚ U''] [FiniteDimensional ℚ U'']

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ V']
  [FiniteDimensional ℚ U] [FiniteDimensional ℚ U'] in
theorem tensorComplexification_map_naturality (f : V →ₗ[ℚ] V') (g : U →ₗ[ℚ] U') :
    ((TensorProduct.map f g).baseChange ℂ).comp
      (tensorComplexificationEquiv (V := V) (U := U)).symm.toLinearMap =
    (tensorComplexificationEquiv (V := V') (U := U')).symm.toLinearMap.comp
      (TensorProduct.map (f.baseChange ℂ) (g.baseChange ℂ)) := by
  ext v u
  simp [tensorComplexificationEquiv_symm_tmul]

namespace MixedHodgeMorphism
variable {H : MixedHodgeStructure V} {H' : MixedHodgeStructure V'} {H'' : MixedHodgeStructure V''}
  {G : MixedHodgeStructure U} {G' : MixedHodgeStructure U'} {G'' : MixedHodgeStructure U''}

/-- Tensor product of actual rational mixed Hodge morphisms. -/
def tensor (f : MixedHodgeMorphism H H') (g : MixedHodgeMorphism G G') :
    MixedHodgeMorphism (H.tensor G) (H'.tensor G') where
  linear := TensorProduct.map f.linear g.linear
  weight_preserves := by
    intro n
    rw [MixedHodgeStructure.tensor_weight_step, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    exact (tensorSubspace_map_le _ _ _ _ f.linear g.linear
      (f.weight_preserves i) (g.weight_preserves (n-i))).trans
        (le_iSup (fun i : ℤ => tensorSubspace (H'.weight.step i) (G'.weight.step (n-i))) i)
  hodge_preserves := by
    intro p
    rw [MixedHodgeStructure.tensor_hodge_step, ← Submodule.map_comp,
      tensorComplexification_map_naturality, Submodule.map_comp,
      MixedHodgeStructure.tensor_hodge_step]
    apply Submodule.map_mono
    rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    exact (tensorSubspace_map_le _ _ _ _ (f.linear.baseChange ℂ) (g.linear.baseChange ℂ)
      (f.hodge_preserves i) (g.hodge_preserves (p-i))).trans
        (le_iSup (fun i : ℤ => tensorSubspace (H'.hodge.step i) (G'.hodge.step (p-i))) i)

@[simp] theorem tensor_linear (f : MixedHodgeMorphism H H') (g : MixedHodgeMorphism G G') :
    (f.tensor g).linear = TensorProduct.map f.linear g.linear := rfl

@[simp] theorem tensor_tmul (f : MixedHodgeMorphism H H') (g : MixedHodgeMorphism G G')
    (v : V) (u : U) : (f.tensor g).linear (v ⊗ₜ[ℚ] u) = f.linear v ⊗ₜ[ℚ] g.linear u := rfl

@[simp] theorem tensor_id (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    (id H).tensor (id G) = id (H.tensor G) := by
  apply linear_ext
  ext v u
  rfl

@[simp] theorem tensor_comp (f : MixedHodgeMorphism H H') (g : MixedHodgeMorphism G G')
    (f' : MixedHodgeMorphism H' H'') (g' : MixedHodgeMorphism G' G'') :
    (f'.comp f).tensor (g'.comp g) = (f'.tensor g').comp (f.tensor g) := by
  apply linear_ext
  exact TensorProduct.map_comp _ _ _ _

end MixedHodgeMorphism
end TensorMorphisms
end CodexAIGC.MixedHodge
