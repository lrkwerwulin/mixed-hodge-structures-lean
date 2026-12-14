import CodexAIGCMixedTensor
import CodexAIGCHodgeEulerPolynomial
import CodexAIGCPureTensorHodgeNumbers

/-! Mixed tensor Hodge numbers from actual weight-graded quotient components. -/
noncomputable section
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
section QuotientDimension
variable {K M E : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup E] [Module K E]

theorem gradedImage_finrank (P Q A : Submodule K M) (hAP : A ≤ P) (hd : Disjoint Q A)
    (e : GradedQuotient P Q ≃ₗ[K] E) :
    Module.finrank K ((A.comap P.subtype).map (e.toLinearMap.comp (gradedClass P Q))) =
      Module.finrank K A := by
  let B := A.comap P.subtype
  let f := (e.toLinearMap.comp (gradedClass P Q)).comp B.subtype
  have hf : Function.Injective f := by
    intro x y hxy
    have heq : gradedClass P Q (x.val-y.val)=0 := by
      have he := e.injective hxy
      change gradedClass P Q x.val = gradedClass P Q y.val at he
      rw [map_sub, he, sub_self]
    have hQ : (x.val-y.val).val ∈ Q :=
      (Submodule.Quotient.mk_eq_zero (relativeSubspace P Q)).mp heq
    have hA : (x.val-y.val).val ∈ A := A.sub_mem x.property y.property
    have hz := Submodule.disjoint_def.mp hd _ hQ hA
    apply Subtype.ext
    apply Subtype.ext
    exact sub_eq_zero.mp hz
  have he := (LinearEquiv.ofInjective f hf).finrank_eq.symm
  have hr : LinearMap.range f = B.map (e.toLinearMap.comp (gradedClass P Q)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hr] at he
  exact he.trans (Submodule.comapSubtypeEquivOfLe hAP).finrank_eq
end QuotientDimension

open Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

/-- Genuine pure components of the tensor graded quotient are grouped tensor quotient images. -/
theorem mixedTensor_graded_component (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (p q : ℤ) :
    ((H.tensor G).graded (p+q)).component p q =
      ⨆ i : {i : MixedTensorIndex // mixedTensorPairWeight i=p+q},
        ⨆ (_ : mixedTensorPairFirst i.val=p), mixedTensorGradedComponent H G (p+q) i := by
  rw [PureHodgeStructure.component_on_weight _ _ _ rfl]
  change (inducedGradedHodge (mixedTensorWeight H G) (mixedTensorHodge H G) (p+q)).step p ⊓
    conjSubmodule ((inducedGradedHodge (mixedTensorWeight H G) (mixedTensorHodge H G) (p+q)).step q) = _
  have he : q=(p+q)-(p+1)+1 := by omega
  have hc := mixedTensorConjGradedHodge_step H G (p+q) (p+1)
  rw [← he] at hc
  rw [mixedTensorGradedHodge_step, hc]
  change (⨆ i ∈ {i | p ≤ mixedTensorPairFirst i.val}, mixedTensorGradedComponent H G (p+q) i) ⊓
    (⨆ i ∈ {i | mixedTensorPairFirst i.val < p+1}, mixedTensorGradedComponent H G (p+q) i) = _
  rw [splitFamily_biSup_inf (mixedTensorGradedComponent H G (p+q))
    (mixedTensorGradedComponents_isInternal H G (p+q)).submodule_iSupIndep
    {i | p ≤ mixedTensorPairFirst i.val} {i | mixedTensorPairFirst i.val < p+1}]
  change (⨆ i ∈ {i | p ≤ mixedTensorPairFirst i.val ∧ mixedTensorPairFirst i.val < p+1},
    mixedTensorGradedComponent H G (p+q) i) =
    ⨆ i ∈ {i | mixedTensorPairFirst i.val=p}, mixedTensorGradedComponent H G (p+q) i
  have hs : {i : {i : MixedTensorIndex // mixedTensorPairWeight i=p+q} |
      p ≤ mixedTensorPairFirst i.val ∧ mixedTensorPairFirst i.val < p+1} =
      {i | mixedTensorPairFirst i.val=p} := by
    ext i
    simp only [Set.mem_setOf_eq]
    omega
  rw [hs]


section SubfamilyRestriction
variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
theorem comap_subfamily_of_le (A : ι → Submodule K M) (P : Submodule K M) (s : Set ι)
    (h : ∀ i ∈ s, A i ≤ P) :
    (⨆ i ∈ s,A i).comap P.subtype = ⨆ i ∈ s,(A i).comap P.subtype := by
  apply Submodule.map_injective_of_injective P.injective_subtype
  rw [Submodule.map_comap_subtype]
  simp only [Submodule.map_iSup, Submodule.map_comap_subtype]
  have ha : (⨆ i ∈ s,A i) ≤ P := iSup_le fun i => iSup_le fun hi => h i hi
  rw [inf_of_le_right ha]
  apply iSup_congr
  intro i
  apply iSup_congr
  intro hi
  exact (inf_of_le_right (h i hi)).symm
end SubfamilyRestriction

namespace MixedHodgeStructure

def tensorHodgePairs (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) : Finset MixedTensorIndex :=
  H.deligne_finite_support.toFinset ×ˢ G.deligne_finite_support.toFinset

private theorem tensorPair_finrank (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (i : MixedTensorIndex) : Module.finrank ℂ (mixedTensorPairComponent H G i) =
      H.hodgeNumber i.1.1 i.1.2 * G.hodgeNumber i.2.1 i.2.2 := by
  let P := H.deligneComponent i.1.1 i.1.2
  let Q := G.deligneComponent i.2.1 i.2.2
  let e := (tensorSubspaceEquiv P Q).trans
    (Submodule.equivMapOfInjective tensorComplexificationEquiv.symm.toLinearMap
      tensorComplexificationEquiv.symm.injective (tensorSubspace P Q))
  have he := e.finrank_eq.symm
  simpa only [mixedTensorPairComponent, P,Q, Module.finrank_tensorProduct,
    H.hodgeNumber_eq_deligne_finrank, G.hodgeNumber_eq_deligne_finrank] using he

private theorem tensorPair_bot_of_not_mem (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (i : MixedTensorIndex) (hi : i ∉ H.tensorHodgePairs G) : mixedTensorPairComponent H G i = ⊥ := by
  classical
  simp only [tensorHodgePairs, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
    not_and_or, not_not] at hi
  rcases hi with hi | hi
  · simp [mixedTensorPairComponent, hi]
  · simp [mixedTensorPairComponent, hi]

private def tensorHodgeLayer (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (p q : ℤ) :
    Submodule ℂ (Carrier (V ⊗[ℚ] U)) :=
  ⨆ i ∈ {i | mixedTensorPairWeight i=p+q ∧ mixedTensorPairFirst i=p}, mixedTensorPairComponent H G i

private theorem tensorHodgeLayer_le_level (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (p q : ℤ) :
    tensorHodgeLayer H G p q ≤ InternalWeightedFamily.level (mixedTensorPairComponent H G) mixedTensorPairWeight (p+q) := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact le_iSup_of_le i (le_iSup_of_le hi.1 le_rfl)

private theorem tensorHodgeLayer_le_weight (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (p q : ℤ) :
    tensorHodgeLayer H G p q ≤ (mixedTensorWeight H G).complexify.step (p+q) := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  simpa only [hi.1] using mixedTensorPairComponent_le_weight H G i

private theorem tensorHodgeLayer_disjoint_lower (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (p q : ℤ) :
    Disjoint ((mixedTensorWeight H G).complexify.step (p+q-1)) (tensorHodgeLayer H G p q) := by
  have hw : (mixedTensorWeight H G).complexify.step (p+q-1) =
      InternalWeightedFamily.cutoff (mixedTensorPairComponent H G) mixedTensorPairWeight (p+q-1) := by
    rw [mixedTensorWeight_eq_iSup]
    simp only [iSup_subtype, InternalWeightedFamily.cutoff]
  rw [hw]
  exact (InternalWeightedFamily.cutoff_disjoint_level _ _ (mixedTensorPairComponents_isInternal H G) (p+q)).mono_right
    (tensorHodgeLayer_le_level H G p q)

private theorem tensorHodgeLayer_projection (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (p q : ℤ) :
    ((tensorHodgeLayer H G p q).comap ((mixedTensorWeight H G).complexify.step (p+q)).subtype).map
      ((mixedTensorWeight H G).extensionProjection (p+q)) = ((H.tensor G).graded (p+q)).component p q := by
  rw [mixedTensor_graded_component]
  unfold tensorHodgeLayer
  rw [comap_subfamily_of_le _ _ _ (by
    intro i hi
    simpa only [hi.1] using mixedTensorPairComponent_le_weight H G i)]
  simp only [Submodule.map_iSup, iSup_subtype, mixedTensorGradedComponent]
  change (⨆ i ∈ {i | mixedTensorPairWeight i=p+q ∧ mixedTensorPairFirst i=p},
    ((mixedTensorPairComponent H G i).comap ((mixedTensorWeight H G).complexify.step (p+q)).subtype).map
      ((mixedTensorWeight H G).extensionProjection (p+q))) = _
  simp only [Set.mem_setOf_eq, iSup_and]

private theorem tensorHodgeLayer_finite (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (p q : ℤ) :
    tensorHodgeLayer H G p q =
      ⨆ i ∈ (H.tensorHodgePairs G).filter (fun i => mixedTensorPairWeight i=p+q ∧ mixedTensorPairFirst i=p),
        mixedTensorPairComponent H G i := by
  classical
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    by_cases hm : i∈H.tensorHodgePairs G
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_filter.mpr ⟨hm,hi⟩) le_rfl)
    · rw [tensorPair_bot_of_not_mem H G i hm]
      exact bot_le
  · refine iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_filter.mp hi).2 le_rfl)

/-- Actual mixed tensor Hodge numbers are the finite convolution of actual graded dimensions. -/
theorem tensor_hodgeNumber (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (p q : ℤ) :
    (H.tensor G).hodgeNumber p q =
      ∑ i ∈ (H.tensorHodgePairs G).filter (fun i => i.1.1+i.2.1=p ∧ i.1.2+i.2.2=q),
        H.hodgeNumber i.1.1 i.1.2 * G.hodgeNumber i.2.1 i.2.2 := by
  classical
  let W := mixedTensorWeight H G
  let e := ambientGradedComparison (W.step (p+q)) (W.step (p+q-1)) (W.predecessor_le (p+q))
  have hd := gradedImage_finrank (W.complexify.step (p+q)) (W.complexify.step (p+q-1))
    (tensorHodgeLayer H G p q) (tensorHodgeLayer_le_weight H G p q)
      (tensorHodgeLayer_disjoint_lower H G p q) e
  change Module.finrank ℂ (((tensorHodgeLayer H G p q).comap (W.complexify.step (p+q)).subtype).map
    (W.extensionProjection (p+q))) = _ at hd
  rw [tensorHodgeLayer_projection, tensorHodgeLayer_finite] at hd
  change Module.finrank ℂ (((H.tensor G).graded (p+q)).component p q) = _
  refine hd.trans ?_
  rw [finrank_biSup_of_independent _ (mixedTensorPairComponents_isInternal H G).submodule_iSupIndep]
  have hs : (H.tensorHodgePairs G).filter (fun i => mixedTensorPairWeight i=p+q ∧ mixedTensorPairFirst i=p) =
      (H.tensorHodgePairs G).filter (fun i => i.1.1+i.2.1=p ∧ i.1.2+i.2.2=q) := by
    apply Finset.filter_congr
    intro i hi
    dsimp [mixedTensorPairWeight,mixedTensorPairFirst]
    omega
  rw [hs]
  apply Finset.sum_congr rfl
  intro i hi
  exact tensorPair_finrank H G i
private theorem tensorPolynomial_sum_apply {α : Type*} (s : Finset α)
    (f : α → AddMonoidAlgebra ℤ (ℤ × ℤ)) (i : ℤ × ℤ) :
    (∑ a∈s,f a) i = ∑ a∈s,f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, AddMonoidAlgebra.coe_add, ih]

/-- Source 3.2(2), referring to II-3: multiplication of the actual mixed Hodge Laurent polynomials. -/
theorem tensor_hodgeEulerPolynomial (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) :
    (H.tensor G).hodgeEulerPolynomial = H.hodgeEulerPolynomial * G.hodgeEulerPolynomial := by
  classical
  apply AddMonoidAlgebra.ext
  intro i
  rcases i with ⟨p,q⟩
  rw [hodgeEulerPolynomial_apply]
  unfold hodgeEulerPolynomial
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  rw [Finset.sum_comm]
  rw [← Finset.sum_product H.deligne_finite_support.toFinset G.deligne_finite_support.toFinset
    (fun i : MixedTensorIndex => AddMonoidAlgebra.single (i.1+i.2)
      ((H.hodgeNumber i.1.1 i.1.2 : ℤ)*(G.hodgeNumber i.2.1 i.2.2 : ℤ)))]
  rw [tensorPolynomial_sum_apply]
  change ((H.tensor G).hodgeNumber p q : ℤ) = ∑ i ∈ H.tensorHodgePairs G,
    (AddMonoidAlgebra.single (i.1+i.2)
      ((H.hodgeNumber i.1.1 i.1.2 : ℤ)*(G.hodgeNumber i.2.1 i.2.2 : ℤ))) (p,q)
  rw [tensor_hodgeNumber, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i.1.1+i.2.1=p ∧ i.1.2+i.2.2=q
  · rcases he with ⟨h1,h2⟩
    have hp : i.1+i.2=(p,q) := Prod.ext h1 h2
    simp [h1,h2,hp]
  · have hn : i.1+i.2 ≠ (p,q) := by
      intro hp
      exact he ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
    simp [he,hn]
end MixedHodgeStructure

end CodexAIGC.MixedHodge
