import CodexAIGCSl2CollectedPrimitiveBasis
import CodexAIGCSl2GroupedBasis
import CodexAIGCSl2StringIrreducibility
import CodexAIGCSl2StringPolynomialClassification

/-! Actual finite internal decomposition into irreducible primitive chains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def primitiveChainIndex := Σ m : ℕ,Fin (primitiveMultiplicityDimension (V := V) m)

instance primitiveChainIndex_decidableEq : DecidableEq (primitiveChainIndex (V := V)) := by
  classical
  exact inferInstance

def primitiveBasisGenerator (m : ℕ) (k : Fin (primitiveMultiplicityDimension (V := V) m)) : V :=
  primitiveMultiplicityBasis (V := V) m k

def primitiveBasisWitness (m : ℕ) (k : Fin (primitiveMultiplicityDimension (V := V) m)) :
    PrimitiveWeightVector (-b) lambda (primitiveBasisGenerator (V := V) m k) (-(m:ℝ)) := by
  apply bookPrimitiveVector
  · intro h
    apply (primitiveMultiplicityBasis (V := V) m).ne_zero k
    exact Subtype.ext h
  · exact (primitiveMultiplicityBasis (V := V) m k).property.1
  · exact Module.End.mem_eigenspace_iff.mp
      (primitiveMultiplicityBasis (V := V) m k).property.2

def primitiveChain (i : primitiveChainIndex (V := V)) : LieSubmodule ℝ RealSl2 V :=
  (primitiveBasisWitness (V := V) i.1 i.2).bookStringSubmodule i.1 rfl

def primitiveBasisGroup :
    (Σ m : ℕ,Σ _j : Fin (m+1),Fin (primitiveMultiplicityDimension (V := V) m)) →
      primitiveChainIndex (V := V) := fun i => ⟨i.1,i.2.2⟩

instance primitiveChainIndex_finite : Finite (primitiveChainIndex (V := V)) := by
  letI := Module.Finite.finite_basis (collectedPrimitiveBasis (V := V))
  apply Finite.of_surjective (primitiveBasisGroup (V := V))
  rintro ⟨m,k⟩
  exact ⟨⟨m,⟨0,k⟩⟩,rfl⟩

theorem primitiveChain_space_eq_grouped (i : primitiveChainIndex (V := V)) :
    (primitiveChain (V := V) i).toSubmodule=
      groupedBasisSpace (collectedPrimitiveBasis (V := V)) (primitiveBasisGroup (V := V)) i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ((raising ell)^j.val) (primitiveMultiplicityBasis (V := V) i.1 i.2 : V)∈_
    rw [← collectedPrimitiveBasis_apply]
    have hsub : Submodule.span ℝ {collectedPrimitiveBasis (V := V) ⟨i.1,⟨j,i.2⟩⟩}≤
        groupedBasisSpace (collectedPrimitiveBasis (V := V)) (primitiveBasisGroup (V := V)) i :=
      le_iSup_of_le ⟨i.1,⟨j,i.2⟩⟩ (le_iSup_of_le rfl le_rfl)
    exact hsub (Submodule.mem_span_singleton_self _)
  · apply iSup_le
    rintro ⟨m,⟨j,k⟩⟩
    apply iSup_le
    intro h
    change (⟨m,k⟩ : primitiveChainIndex (V := V))=i at h
    cases h
    apply Submodule.span_le.mpr
    rintro v (rfl : v=collectedPrimitiveBasis (V := V) ⟨m,⟨j,k⟩⟩)
    rw [collectedPrimitiveBasis_apply]
    exact PrimitiveWeightVector.stringVector_mem m j

theorem primitiveChains_internal :
    DirectSum.IsInternal (fun i => (primitiveChain (V := V) i).toSubmodule) := by
  letI := Module.Finite.finite_basis (collectedPrimitiveBasis (V := V))
  have heq : (fun i => (primitiveChain (V := V) i).toSubmodule)=
      groupedBasisSpace (collectedPrimitiveBasis (V := V)) (primitiveBasisGroup (V := V)) :=
    funext primitiveChain_space_eq_grouped
  rw [heq]
  exact groupedBasis_internal _ _

theorem primitiveChain_irreducible (i : primitiveChainIndex (V := V))
    (U : LieSubmodule ℝ RealSl2 (primitiveChain (V := V) i)) : U=⊥ ∨ U=⊤ :=
  (primitiveBasisWitness (V := V) i.1 i.2).bookString_irreducible i.1 rfl U

def primitiveChainPolynomialEquiv (i : primitiveChainIndex (V := V)) :
    primitiveChain (V := V) i ≃ₗ⁅ℝ,RealSl2⁆ PolynomialModel.Homogeneous i.1 :=
  (primitiveBasisWitness (V := V) i.1 i.2).bookStringPolynomialEquiv i.1 rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz
