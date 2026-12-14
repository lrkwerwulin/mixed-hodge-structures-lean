import CodexAIGCRealHodgeTensor
import CodexAIGCPureTensorHodgeNumbers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CodexAIGC.MixedHodge.RealHodgeStructure
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

def tensorHodgePairs (H : RealHodgeStructure V) (G : RealHodgeStructure U) : Finset TensorIndex :=
  H.finite_support.toFinset ×ˢ G.finite_support.toFinset

theorem tensorPairComponent_finrank (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i : TensorIndex) : Module.finrank ℂ (H.tensorPairComponent G i)=
      H.hodgeNumber i.1.1 i.1.2 * G.hodgeNumber i.2.1 i.2.2 := by
  let e := (tensorSubspaceEquiv (H.component i.1) (G.component i.2)).trans
    (Submodule.equivMapOfInjective RealComplexification.tensorComplexificationEquiv.symm.toLinearMap
      RealComplexification.tensorComplexificationEquiv.symm.injective
      (tensorSubspace (H.component i.1) (G.component i.2)))
  simpa only [tensorPairComponent,hodgeNumber,Module.finrank_tensorProduct,Prod.eta] using e.finrank_eq.symm

private theorem tensorPair_eq_bot_of_not_mem (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i : TensorIndex) (hi : i∉H.tensorHodgePairs G) : H.tensorPairComponent G i=⊥ := by
  simp only [tensorHodgePairs,Finset.mem_product,not_and_or] at hi
  change (tensorSubspace (H.component i.1) (G.component i.2)).map _=⊥
  rcases hi with hi | hi
  · have hz : H.component i.1=⊥ := by
      simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_not] using hi
    simp [hz]
  · have hz : G.component i.2=⊥ := by
      simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_not] using hi
    simp [hz]

theorem tensor_component_eq_finite_iSup (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (p q : ℤ) : (H.tensor G).component (p,q)=
      ⨆ i∈(H.tensorHodgePairs G).filter (fun i => tensorDegree i=(p,q)),H.tensorPairComponent G i := by
  rw [tensor_component]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    by_cases hm : i∈H.tensorHodgePairs G
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_filter.mpr ⟨hm,hi⟩) le_rfl)
    · rw [tensorPair_eq_bot_of_not_mem H G i hm]
      exact bot_le
  · refine iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_filter.mp hi).2 le_rfl)

theorem tensor_hodgeNumber (H : RealHodgeStructure V) (G : RealHodgeStructure U) (p q : ℤ) :
    (H.tensor G).hodgeNumber p q=
      ∑ i∈(H.tensorHodgePairs G).filter (fun i => tensorDegree i=(p,q)),
        H.hodgeNumber i.1.1 i.1.2 * G.hodgeNumber i.2.1 i.2.2 := by
  unfold hodgeNumber
  rw [H.tensor_component_eq_finite_iSup G p q]
  rw [finrank_biSup_of_independent _ (H.tensorPairComponents_isInternal G).submodule_iSupIndep]
  apply Finset.sum_congr rfl
  intro i hi
  exact H.tensorPairComponent_finrank G i
end CodexAIGC.MixedHodge.RealHodgeStructure