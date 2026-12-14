import CodexAIGCFinitePureGradedRealization

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FinitePureGradedCat
open CategoryTheory Complexification

def coordinateObject (X : FinitePureGradedCat.{u}) (k : ℤ) : MixedHodgeCat.{u} where
  carrier := (X.piece k).carrier
  hodge := (X.piece k).hodge.toMixed

def coordinateProjection (X : FinitePureGradedCat.{u}) (k : ℤ) : splitObject X ⟶ coordinateObject X k where
  linear := X.carrierEvaluation k
  weight_preserves n := by
    by_cases hn : n < k
    · change (X.weightStep n).map _ ≤ (IncreasingFiltration.concentrated k).step n
      simp only [IncreasingFiltration.concentrated,hn,if_pos]
      rintro z ⟨x,hx,rfl⟩
      exact hx k hn
    · change _ ≤ (IncreasingFiltration.concentrated k).step n
      simp [IncreasingFiltration.concentrated,hn]
  hodge_preserves p := by
    rintro z ⟨x,hx,rfl⟩
    change x ∈ X.hodgeStep p at hx
    simp only [hodgeStep,Submodule.mem_iInf,Submodule.mem_comap] at hx
    exact hx k

def coordinateInclusion (X : FinitePureGradedCat.{u}) (k : ℤ) : coordinateObject X k ⟶ splitObject X where
  linear := X.carrierSingle k
  weight_preserves n := by
    rintro z ⟨x,hx,rfl⟩
    by_cases hn : n < k
    · have hx0 : x = 0 := by
        change x ∈ (IncreasingFiltration.concentrated k).step n at hx
        simpa [IncreasingFiltration.concentrated,hn] using hx
      rw [hx0,map_zero]
      exact Submodule.zero_mem _
    · intro j hj
      have hne : j ≠ k := by omega
      change ((LinearMap.single ℚ (fun i => (X.piece i).carrier) k) x) j = 0
      rw [LinearMap.single_apply]
      exact Pi.single_eq_of_ne hne _
  hodge_preserves p := by
    rintro z ⟨x,hx,rfl⟩
    have h := X.weightSingle_mem_hodge k p x hx
    have he : (X.weightFiltration.step k).subtype.comp (X.weightNumeratorSingle k) = X.carrierSingle k := rfl
    have hc := congrArg (fun a => a.baseChange ℂ) he
    rw [LinearMap.baseChange_comp] at hc
    change (X.carrierSingle k).baseChange ℂ x ∈ X.hodgeFiltration.step p
    exact (congrArg (fun a => a x) hc) ▸ h

theorem carrier_sum_singles (X : FinitePureGradedCat.{u}) (x : RationalCarrier X) :
    ∑ k ∈ X.support, X.carrierSingle k (x k) = x := by
  classical
  funext k
  rw [Finset.sum_apply]
  by_cases hk : k ∈ X.support
  · rw [Finset.sum_eq_single k]
    · simp [carrierSingle,LinearMap.single_apply]
    · intro j _ hne
      simp [carrierSingle,LinearMap.single_apply,Pi.single_eq_of_ne (Ne.symm hne)]
    · exact fun hn => (hn hk).elim
  · haveI := X.outside_zero k hk
    exact Subsingleton.elim _ _

end CodexAIGC.MixedHodge.FinitePureGradedCat
