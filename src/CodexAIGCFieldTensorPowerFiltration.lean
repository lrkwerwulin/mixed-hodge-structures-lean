import CodexAIGCFieldTensorPowerGenerators
import CodexAIGCPureTensorPowerFiltration

/-! Actual real-field tensor-power multidegrees, their intrinsic Hodge
filtration and genuine permutation morphisms. Prepared for compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open FieldComplexification FieldTensor FieldTensorPowers
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

namespace FieldPureHodgeStructure
variable {k : ℤ}

private theorem tensorPower_zero_step (H : FieldPureHodgeStructure K V k) :
    (H.tensorPower 0).hodge.step 0 = ⊤ := by
  rw [tensorPower, reweight_hodge_step, transport_hodge_step]
  simp only [scalarUnit, DecreasingFiltration.concentrated, le_refl, if_true, Submodule.comap_top]

/-- Products of vectors in filtration degrees `rᵢ` lie in the sum filtration degree. -/
theorem tensorPower_tprod_mem_hodge (H : FieldPureHodgeStructure K V k) (n : ℕ)
    (r : Fin n → ℤ) (x : Fin n → Carrier (K := K) V) (hx : ∀ i,x i∈H.hodge.step (r i)) :
    (complexEquiv n).symm (PiTensorProduct.tprod ℂ x) ∈
      (H.tensorPower n).hodge.step (∑ i,r i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,tensorPower_zero_step]
    trivial
  | succ n ih =>
    let a : ℤ := ∑ i : Fin n,r (Fin.castAdd 1 i)
    let y := (complexEquiv n).symm
      (PiTensorProduct.tprod ℂ (fun i : Fin n => x (Fin.castAdd 1 i)))
    have hy : y∈(H.tensorPower n).hodge.step a := ih
      (fun i : Fin n => r (Fin.castAdd 1 i)) (fun i => x (Fin.castAdd 1 i))
      (fun i => hx (Fin.castAdd 1 i))
    have hs : (∑ i,r i)-a=r (Fin.last n) := by
      simp only [Fin.sum_univ_castSucc]
      change (∑ i : Fin n,r (Fin.castAdd 1 i))+r (Fin.last n)-a=r (Fin.last n)
      dsimp [a]
      abel
    have ht : y ⊗ₜ[ℂ] x (Fin.last n) ∈ tensorSubspace
        ((H.tensorPower n).hodge.step a) (H.hodge.step ((∑ i,r i)-a)) := by
      refine ⟨(⟨y,hy⟩ ⊗ₜ[ℂ] ⟨x (Fin.last n),?_⟩),rfl⟩
      rw [hs]
      exact hx (Fin.last n)
    have hinc : (tensorSubspace ((H.tensorPower n).hodge.step a)
        (H.hodge.step ((∑ i,r i)-a))).map FieldTensor.tensorComplexificationEquiv.symm.toLinearMap ≤
        ((H.tensorPower n).tensor H).hodge.step (∑ i,r i) := by
      rw [tensor_hodge_step]
      exact le_iSup (fun b : ℤ => (tensorSubspace ((H.tensorPower n).hodge.step b)
        (H.hodge.step ((∑ i,r i)-b))).map FieldTensor.tensorComplexificationEquiv.symm.toLinearMap) a
    have hmem := hinc (Submodule.mem_map_of_mem ht)
    rw [tensorPower,reweight_hodge_step,forwardTransport_hodge_step]
    change _ ∈ (((H.tensorPower n).tensor H).hodge.step (∑ i,r i)).map _
    rw [← append_last (V := Carrier (K := K) V) n x,complexEquiv_symm_append_tprod]
    exact Submodule.mem_map_of_mem hmem

/-- Products of genuine Hodge components have their summed bidegree. -/
theorem tensorPower_tprod_mem_component (H : FieldPureHodgeStructure K V k) (n : ℕ)
    (r : Fin n → ℤ) (x : Fin n → Carrier (K := K) V)
    (hx : ∀ i,x i∈H.component (r i) (k-r i)) :
    (complexEquiv n).symm (PiTensorProduct.tprod ℂ x) ∈
      (H.tensorPower n).component (∑ i,r i) ((n:ℤ)*k-(∑ i,r i)) := by
  rw [(H.tensorPower n).component_on_weight _ _ (by omega)]
  constructor
  · apply H.tensorPower_tprod_mem_hodge n r x
    intro i
    have hi := hx i
    rw [H.component_on_weight _ _ (by omega)] at hi
    exact hi.1
  · change (complexEquiv n).symm (PiTensorProduct.tprod ℂ x) ∈
      FieldComplexification.conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-(∑ i,r i)))
    rw [FieldComplexification.mem_conjSubmodule,complexEquiv_symm_conjugation_tprod]
    have ht := H.tensorPower_tprod_mem_hodge n (fun i => k-r i) (fun i => FieldComplexification.conj (x i)) (by
      intro i
      have hi := hx i
      rw [H.component_on_weight _ _ (by omega)] at hi
      have hh : x i ∈ FieldComplexification.conjSubmodule (H.hodge.step (k-r i)) := hi.2
      rw [FieldComplexification.mem_conjSubmodule] at hh
      exact hh)
    have hs : (∑ i : Fin n, (k-r i))=(n:ℤ)*k-(∑ i,r i) := by
      simp [Finset.sum_sub_distrib,Finset.sum_const]
    rw [hs] at ht
    exact ht
/-- Actual tensor-power subspace attached to one Hodge index in each factor. -/
def tensorPowerMultiComponent (H : FieldPureHodgeStructure K V k) (n : ℕ) (r : Fin n → ℤ) :
    Submodule ℂ (Carrier (K := K) (TensorPower K n V)) :=
  (PiTensorFamilies.subspace n (fun i => H.component (r i) (k-r i))).map
    (complexEquiv n).symm.toLinearMap

theorem tensorPowerMultiComponents_isInternal (H : FieldPureHodgeStructure K V k) (n : ℕ) :
    DirectSum.IsInternal (H.tensorPowerMultiComponent n) := by
  have h := PiTensorFamilies.subspaces_isInternal
    (fun r => H.component r (k-r)) H.components_isInternal n
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact LinearMap.iSupIndep_map (complexEquiv n).symm.toLinearMap
      (complexEquiv n).symm.injective h.submodule_iSupIndep
  · unfold tensorPowerMultiComponent
    rw [← Submodule.map_iSup,h.submodule_iSup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ (complexEquiv n).symm.surjective

theorem tensorPowerMultiComponent_le_component (H : FieldPureHodgeStructure K V k) (n : ℕ)
    (r : Fin n → ℤ) :
    H.tensorPowerMultiComponent n r ≤
      (H.tensorPower n).component (∑ i,r i) ((n:ℤ)*k-(∑ i,r i)) := by
  rintro y ⟨t,⟨u,rfl⟩,rfl⟩
  induction u using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul,PiTensorProduct.mapIncl,PiTensorProduct.map_tprod]
    exact Submodule.smul_mem _ c
      (H.tensorPower_tprod_mem_component n r (fun i => (x i : Carrier (K := K) V)) (fun i => (x i).property))
  | add u v hu hv =>
    simpa only [map_add] using Submodule.add_mem _ hu hv
/-- Actual tensor-power components are sums of tensor subspaces of the summed Hodge degree. -/
theorem tensorPower_component (H : FieldPureHodgeStructure K V k) (n : ℕ) (p : ℤ) :
    (H.tensorPower n).component p ((n:ℤ)*k-p) =
      ⨆ r : Fin n → ℤ,⨆ (_ : (∑ i,r i)=p),H.tensorPowerMultiComponent n r := by
  let A := fun p : ℤ => (H.tensorPower n).component p ((n:ℤ)*k-p)
  let B := fun p : ℤ => ⨆ r : Fin n → ℤ,⨆ (_ : (∑ i,r i)=p),H.tensorPowerMultiComponent n r
  have hB := groupedFamily_isInternal (H.tensorPowerMultiComponent n)
    (fun r : Fin n → ℤ => ∑ i,r i) (H.tensorPowerMultiComponents_isInternal n)
  have hBA : ∀ p,B p ≤ A p := by
    intro p
    refine iSup_le fun r => iSup_le fun hr => ?_
    have h := H.tensorPowerMultiComponent_le_component n r
    simpa only [hr] using h
  exact (PiTensorFamilies.family_eq_of_le_of_span A B
    (H.tensorPower n).components_independent hBA hB.submodule_iSup_eq_top p).symm

/-- Intrinsic multidegree description of the actual tensor-power Hodge filtration. -/
theorem tensorPower_hodge_step (H : FieldPureHodgeStructure K V k) (n : ℕ) (p : ℤ) :
    (H.tensorPower n).hodge.step p =
      ⨆ r : Fin n → ℤ,⨆ (_ : p≤∑ i,r i),H.tensorPowerMultiComponent n r := by
  rw [(H.tensorPower n).step_eq_iSup_components]
  apply le_antisymm
  · refine iSup_le fun q => ?_
    rw [H.tensorPower_component n q.val]
    refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup_of_le r (le_iSup_of_le (hr.symm ▸ q.property) le_rfl)
  · refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup_of_le ⟨(∑ i,r i),hr⟩ (H.tensorPowerMultiComponent_le_component n r)
private theorem tensorPowerMultiComponent_reindex_le (H : FieldPureHodgeStructure K V k)
    (n : ℕ) (e : Equiv.Perm (Fin n)) (r : Fin n → ℤ) :
    (H.tensorPowerMultiComponent n r).map
      ((PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap.baseChange ℂ) ≤
      (H.tensorPower n).hodge.step (∑ i,r i) := by
  rintro y ⟨t,⟨u,⟨v,rfl⟩,rfl⟩,rfl⟩
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul,PiTensorProduct.mapIncl,PiTensorProduct.map_tprod]
    apply Submodule.smul_mem _ c
    change ((PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap.baseChange ℂ)
      ((complexEquiv n).symm (PiTensorProduct.tprod ℂ (fun i => (x i : Carrier (K := K) V)))) ∈ _
    rw [complexEquiv_symm_reindex,PiTensorProduct.reindex_tprod]
    have ht := H.tensorPower_tprod_mem_hodge n (fun i => r (e.symm i))
      (fun i => (x (e.symm i) : Carrier (K := K) V)) (by
        intro i
        exact H.component_le_step _ _ (x (e.symm i)).property)
    have hs : (∑ i,r (e.symm i))=(∑ i,r i) := e.symm.sum_comp r
    simpa only [hs] using ht
  | add u v hu hv =>
    simpa only [map_add] using Submodule.add_mem _ hu hv

/-- Every actual permutation of real-field tensor factors is a pure Hodge morphism. -/
def tensorPowerPermutation (H : FieldPureHodgeStructure K V k) (n : ℕ) (e : Equiv.Perm (Fin n)) :
    FieldPureHodgeMorphism (H.tensorPower n) (H.tensorPower n) where
  linear := (PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap
  preserves := by
    intro p
    nth_rw 1 [H.tensorPower_hodge_step n p]
    rw [Submodule.map_iSup]
    refine iSup_le fun r => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hr => ?_
    exact (H.tensorPowerMultiComponent_reindex_le n e r).trans
      ((H.tensorPower n).hodge.antitone hr)
end FieldPureHodgeStructure
end CodexAIGC.MixedHodge
