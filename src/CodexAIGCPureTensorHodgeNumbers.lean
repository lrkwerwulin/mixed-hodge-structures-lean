import CodexAIGCPureDualHodgeNumbers
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Tensor Hodge dimensions and multiplication of the actual finite Laurent polynomials. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped DirectSum TensorProduct
namespace CodexAIGC.MixedHodge
open Complexification

section IndependentDimensions
variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [DecidableEq ι]

theorem finrank_biSup_of_independent (A : ι → Submodule K M) (hA : iSupIndep A) (s : Finset ι) :
    Module.finrank K ↥(⨆ i∈s,A i) = ∑ i∈s,Module.finrank K (A i) := by
  let P : Submodule K M := ⨆ i∈s,A i
  let B := fun i : s => (A i.val).comap P.subtype
  have hB : DirectSum.IsInternal B :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep (s : Set ι) (hA.comp Subtype.val_injective)
  let e := (DirectSum.congrLinearEquiv (fun i : s =>
    Submodule.comapSubtypeEquivOfLe (show A i.val ≤ P from le_biSup A i.property))).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap B) hB)
  have he := e.finrank_eq.symm
  simp only [Module.finrank_directSum] at he
  exact he.trans (Finset.sum_coe_sort s (fun i => Module.finrank K (A i)))
end IndependentDimensions

section TensorSubspaces
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

@[simp] theorem tensorSubspace_bot_left (Q : Submodule K N) :
    tensorSubspace (⊥ : Submodule K M) Q = ⊥ := by
  simp only [tensorSubspace,TensorProduct.range_mapIncl,Submodule.map₂_bot_left]

@[simp] theorem tensorSubspace_bot_right (P : Submodule K M) :
    tensorSubspace P (⊥ : Submodule K N) = ⊥ := by
  simp only [tensorSubspace,TensorProduct.range_mapIncl,Submodule.map₂_bot_right]
end TensorSubspaces

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
namespace PureHodgeStructure
variable {k l : ℤ}

def tensorHodgePairs (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) : Finset (ℤ × ℤ) :=
  H.components_finite_support.toFinset ×ˢ G.components_finite_support.toFinset

private theorem tensorPairComponent_finrank (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (a b : ℤ) :
    Module.finrank ℂ (tensorPairComponent (HodgeDecomposition.ofPure H) (HodgeDecomposition.ofPure G) (a,b)) =
      H.hodgeNumber a (k-a) * G.hodgeNumber b (l-b) := by
  let P := H.component a (k-a)
  let Q := G.component b (l-b)
  let e := (tensorSubspaceEquiv P Q).trans
    (Submodule.equivMapOfInjective tensorComplexificationEquiv.symm.toLinearMap
      tensorComplexificationEquiv.symm.injective (tensorSubspace P Q))
  have h := e.finrank_eq.symm
  simpa only [Module.finrank_tensorProduct, P, Q, tensorPairComponent, HodgeDecomposition.ofPure, hodgeNumber] using h

private theorem tensorPairComponent_eq_bot_of_not_mem (H : PureHodgeStructure V k)
    (G : PureHodgeStructure U l) (i : ℤ × ℤ) (hi : i∉H.tensorHodgePairs G) :
    tensorPairComponent (HodgeDecomposition.ofPure H) (HodgeDecomposition.ofPure G) i = ⊥ := by
  simp only [tensorHodgePairs,Finset.mem_product,not_and_or] at hi
  change (tensorSubspace (H.component i.1 (k-i.1)) (G.component i.2 (l-i.2))).map _ = ⊥
  rcases hi with hi | hi
  · have hz : H.component i.1 (k-i.1)=⊥ := by
      simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_not] using hi
    simp [hz]
  · have hz : G.component i.2 (l-i.2)=⊥ := by
      simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_not] using hi
    simp [hz]

private theorem tensor_component_eq_finite_iSup (H : PureHodgeStructure V k)
    (G : PureHodgeStructure U l) (p : ℤ) :
    (H.tensor G).component p (k+l-p) =
      ⨆ i ∈ (H.tensorHodgePairs G).filter (fun i => i.1+i.2=p),
        tensorPairComponent (HodgeDecomposition.ofPure H) (HodgeDecomposition.ofPure G) i := by
  rw [tensor_component]
  change (⨆ i : ℤ × ℤ,⨆ (_ : i.1+i.2=p),
    tensorPairComponent (HodgeDecomposition.ofPure H) (HodgeDecomposition.ofPure G) i) = _
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    by_cases hm : i∈H.tensorHodgePairs G
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_filter.mpr ⟨hm,hi⟩) le_rfl)
    · rw [tensorPairComponent_eq_bot_of_not_mem H G i hm]
      exact bot_le
  · refine iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_filter.mp hi).2 le_rfl)

/-- Tensor Hodge dimensions are the genuine convolution of component dimensions. -/
theorem tensor_hodgeNumber (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) (p : ℤ) :
    (H.tensor G).hodgeNumber p (k+l-p) =
      ∑ i ∈ (H.tensorHodgePairs G).filter (fun i => i.1+i.2=p),
        H.hodgeNumber i.1 (k-i.1) * G.hodgeNumber i.2 (l-i.2) := by
  unfold hodgeNumber
  rw [H.tensor_component_eq_finite_iSup G p]
  rw [finrank_biSup_of_independent _
    (tensorPairComponents_isInternal (HodgeDecomposition.ofPure H) (HodgeDecomposition.ofPure G)).submodule_iSupIndep]
  apply Finset.sum_congr rfl
  intro i hi
  exact H.tensorPairComponent_finrank G i.1 i.2

private theorem polynomial_sum_apply {α : Type*} (s : Finset α)
    (f : α → AddMonoidAlgebra ℤ (ℤ × ℤ)) (i : ℤ × ℤ) :
    (∑ a∈s,f a) i = ∑ a∈s,f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, AddMonoidAlgebra.coe_add, ih]

/-- The finite Laurent polynomial records precisely the actual component dimensions. -/
theorem hodgePolynomial_apply (H : PureHodgeStructure V k) (p q : ℤ) :
    H.hodgePolynomial (p,q) = (H.hodgeNumber p q : ℤ) := by
  unfold hodgePolynomial
  rw [polynomial_sum_apply]
  by_cases hw : p+q=k
  · have hq : q=k-p := by omega
    subst q
    rw [Finset.sum_eq_single p]
    · simp
    · intro b hb hbp
      simp [Prod.mk.injEq, hbp]
    · intro hp
      have hz : H.component p (k-p)=⊥ := by
        simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_not] using hp
      simp [hodgeNumber,hz]
  · rw [H.hodgeNumber_off_weight p q hw]
    simp only [Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : (b,k-b)≠(p,q) := by
      intro he
      have h1:=congrArg Prod.fst he
      have h2:=congrArg Prod.snd he
      omega
    simp [hne]
/-- Tensor product multiplies the actual finite Hodge Laurent polynomials. -/
theorem tensor_hodgePolynomial (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) :
    (H.tensor G).hodgePolynomial = H.hodgePolynomial * G.hodgePolynomial := by
  classical
  apply AddMonoidAlgebra.ext
  intro i
  rcases i with ⟨p,q⟩
  rw [hodgePolynomial_apply]
  unfold hodgePolynomial
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  rw [Finset.sum_comm]
  simp only [Prod.mk_add_mk]
  rw [← Finset.sum_product H.components_finite_support.toFinset
    G.components_finite_support.toFinset
    (fun i : ℤ × ℤ => AddMonoidAlgebra.single
      (i.1+i.2,(k-i.1)+(l-i.2))
      ((H.hodgeNumber i.1 (k-i.1):ℤ)*(G.hodgeNumber i.2 (l-i.2):ℤ)))]
  rw [polynomial_sum_apply]
  change ((H.tensor G).hodgeNumber p q : ℤ) =
    ∑ i∈H.tensorHodgePairs G,
      (AddMonoidAlgebra.single (i.1+i.2,(k-i.1)+(l-i.2))
        ((H.hodgeNumber i.1 (k-i.1):ℤ)*(G.hodgeNumber i.2 (l-i.2):ℤ))) (p,q)
  by_cases hw : p+q=k+l
  · have hq : q=k+l-p := by omega
    subst q
    rw [H.tensor_hodgeNumber G p]
    simp only [Nat.cast_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i.1+i.2=p
    · have hsecond : (k-i.1)+(l-i.2)=k+l-p := by omega
      simp [h,hsecond]
    · simp [h,Prod.mk.injEq]
  · rw [(H.tensor G).hodgeNumber_off_weight p q hw]
    simp only [Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hne : (i.1+i.2,(k-i.1)+(l-i.2))≠(p,q) := by
      intro he
      have h1:=congrArg Prod.fst he
      have h2:=congrArg Prod.snd he
      omega
    simp [hne]
end PureHodgeStructure
end CodexAIGC.MixedHodge
