import CodexAIGCFieldHodgeDecomposition
import CodexAIGCFieldMixedTensorHelpers
noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open FieldComplexification
section PureTensor
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [FiniteDimensional K V] [FiniteDimensional K U]
variable {k l : ℤ}

/-- The actual coefficient-field tensor subspace attached to a pair of Hodge indices. -/
def fieldTensorPairComponent (D : FieldHodgeDecomposition K V k) (E : FieldHodgeDecomposition K U l)
    (i : ℤ × ℤ) : Submodule ℂ (Carrier (K:=K) (V ⊗[K] U)) :=
  (tensorSubspace (D.component i.1) (E.component i.2)).map
    FieldTensor.tensorComplexificationEquiv.symm.toLinearMap

theorem fieldTensorPairComponents_isInternal (D : FieldHodgeDecomposition K V k)
    (E : FieldHodgeDecomposition K U l) : DirectSum.IsInternal (fieldTensorPairComponent D E) := by
  have h := tensorSubspaces_isInternal D.component E.component D.internal E.internal
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact LinearMap.iSupIndep_map FieldTensor.tensorComplexificationEquiv.symm.toLinearMap
      FieldTensor.tensorComplexificationEquiv.symm.injective h.submodule_iSupIndep
  · unfold fieldTensorPairComponent
    rw [← Submodule.map_iSup, h.submodule_iSup_eq_top]
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ FieldTensor.tensorComplexificationEquiv.symm.surjective

private theorem fieldTensorConjugation_mem (D : FieldHodgeDecomposition K V k)
    (E : FieldHodgeDecomposition K U l) (p q : ℤ) {x : Carrier (K:=K) V ⊗[ℂ] Carrier (K:=K) U}
    (hx : x ∈ tensorSubspace (D.component p) (E.component q)) :
    FieldTensor.tensorConjugation x ∈ tensorSubspace (D.component (k-p)) (E.component (l-q)) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => simp [tensorSubspace]
  | tmul a b =>
    have ha : conj (a : Carrier (K:=K) V) ∈ D.component (k-p) := by
      rw [← D.conjugate p, mem_conjSubmodule]
      simp only [conj_conj]; exact a.property
    have hb : conj (b : Carrier (K:=K) U) ∈ E.component (l-q) := by
      rw [← E.conjugate q, mem_conjSubmodule]
      simp only [conj_conj]; exact b.property
    exact ⟨(⟨conj a, ha⟩ ⊗ₜ[ℂ] ⟨conj b, hb⟩), rfl⟩
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb

private theorem fieldTensorPairComponent_conj_le (D : FieldHodgeDecomposition K V k)
    (E : FieldHodgeDecomposition K U l) (p q : ℤ) :
    conjSubmodule (fieldTensorPairComponent D E (p,q)) ≤ fieldTensorPairComponent D E (k-p,l-q) := by
  rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨FieldTensor.tensorConjugation z, fieldTensorConjugation_mem D E p q hz, ?_⟩
  apply FieldTensor.tensorComplexificationEquiv.injective
  change FieldTensor.tensorComplexificationEquiv (FieldTensor.tensorComplexificationEquiv.symm (FieldTensor.tensorConjugation z)) =
    FieldTensor.tensorComplexificationEquiv (conj (FieldTensor.tensorComplexificationEquiv.symm z))
  rw [FieldTensor.tensorComplexificationEquiv.apply_symm_apply, FieldTensor.tensorComplexificationEquiv_conjugation,
    FieldTensor.tensorComplexificationEquiv.apply_symm_apply]

theorem fieldTensorPairComponent_conjugate (D : FieldHodgeDecomposition K V k)
    (E : FieldHodgeDecomposition K U l) (p q : ℤ) :
    conjSubmodule (fieldTensorPairComponent D E (p,q)) = fieldTensorPairComponent D E (k-p,l-q) := by
  apply le_antisymm (fieldTensorPairComponent_conj_le D E p q)
  intro x hx
  have h := fieldTensorPairComponent_conj_le D E (k-p) (l-q)
  have hx' : conj x ∈ conjSubmodule (fieldTensorPairComponent D E (k-p,l-q)) := by
    simpa using hx
  have hh := h hx'
  simpa using (mem_conjSubmodule (fieldTensorPairComponent D E (p,q)) x).mpr (by simpa using hh)

/-- Convolution of the first Hodge indices, on the genuine coefficient-field tensor product. -/
def fieldTensorComponent (D : FieldHodgeDecomposition K V k) (E : FieldHodgeDecomposition K U l)
    (r : ℤ) : Submodule ℂ (Carrier (K:=K) (V ⊗[K] U)) :=
  ⨆ i : ℤ × ℤ, ⨆ (_ : i.1 + i.2 = r), fieldTensorPairComponent D E i

private theorem fieldTensorComponent_conj_le (D : FieldHodgeDecomposition K V k)
    (E : FieldHodgeDecomposition K U l) (r : ℤ) :
    conjSubmodule (fieldTensorComponent D E r) ≤ fieldTensorComponent D E (k+l-r) := by
  unfold fieldTensorComponent
  rw [conjSubmodule_iSup]
  refine iSup_le fun i => ?_
  rw [conjSubmodule_iSup]
  refine iSup_le fun hi => ?_
  rw [show i = (i.1,i.2) from rfl, fieldTensorPairComponent_conjugate]
  exact le_iSup_of_le (k-i.1,l-i.2) (le_iSup_of_le (by dsimp; omega) le_rfl)

theorem fieldTensorComponent_conjugate (D : FieldHodgeDecomposition K V k)
    (E : FieldHodgeDecomposition K U l) (r : ℤ) :
    conjSubmodule (fieldTensorComponent D E r) = fieldTensorComponent D E (k+l-r) := by
  apply le_antisymm (fieldTensorComponent_conj_le D E r)
  have h := Submodule.map_mono (f := conj.toLinearMap) (fieldTensorComponent_conj_le D E (k+l-r))
  change conjSubmodule (conjSubmodule (fieldTensorComponent D E (k+l-r))) ≤
    conjSubmodule (fieldTensorComponent D E (k+l-(k+l-r))) at h
  simpa only [show k+l-(k+l-r)=r by omega, conjSubmodule_conjSubmodule] using h

/-- Tensor product of coefficient-field Hodge decompositions; pure weight is a theorem of the construction. -/
def FieldHodgeDecomposition.tensor (D : FieldHodgeDecomposition K V k) (E : FieldHodgeDecomposition K U l) :
    FieldHodgeDecomposition K (V ⊗[K] U) (k+l) where
  component := fieldTensorComponent D E
  internal := groupedFamily_isInternal (fieldTensorPairComponent D E) (fun i => i.1+i.2)
    (fieldTensorPairComponents_isInternal D E)
  conjugate := fieldTensorComponent_conjugate D E

/-- The coefficient-field pure tensor product, obtained from the proved convolution decomposition. -/
def FieldPureHodgeStructure.tensor (H : FieldPureHodgeStructure K V k) (G : FieldPureHodgeStructure K U l) :
    FieldPureHodgeStructure K (V ⊗[K] U) (k+l) :=
  (FieldHodgeDecomposition.tensor (FieldHodgeDecomposition.ofPure H) (FieldHodgeDecomposition.ofPure G)).toPure

/-- On its weight, the pure tensor component is exactly the tensor convolution. -/
theorem FieldPureHodgeStructure.tensor_component (H : FieldPureHodgeStructure K V k)
    (G : FieldPureHodgeStructure K U l) (r : ℤ) :
    (H.tensor G).component r (k+l-r) =
      ⨆ i : ℤ × ℤ, ⨆ (_ : i.1+i.2=r),
        (tensorSubspace (H.component i.1 (k-i.1)) (G.component i.2 (l-i.2))).map
          FieldTensor.tensorComplexificationEquiv.symm.toLinearMap := by
  exact (FieldHodgeDecomposition.tensor (FieldHodgeDecomposition.ofPure H)
    (FieldHodgeDecomposition.ofPure G)).toPure_component r


end PureTensor
end CodexAIGC.MixedHodge
