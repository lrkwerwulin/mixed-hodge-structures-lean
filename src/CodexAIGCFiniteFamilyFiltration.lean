import CodexAIGCMixedTensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K : Type*} [Field K] {ι : Type*} {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  {V : Type*} [AddCommGroup V] [Module K V]

/-- A finite family of bounded filtrations has common lower and upper bounds. -/
theorem increasing_common_bounds (T : ∀ i, IncreasingFiltration K (M i)) (S : Finset ι) :
    ∃ a b : ℤ, ∀ i ∈ S, (T i).step a=⊥ ∧ (T i).step b=⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,b,hab⟩ := ih
    obtain ⟨c,d,hc,hd⟩ := (T i).bounded
    refine ⟨min a c,max b d,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · constructor
      · apply bot_unique
        rw [← hc]
        exact (T j).monotone (min_le_right _ _)
      · apply top_unique
        rw [← hd]
        exact (T j).monotone (le_max_right _ _)
    · constructor
      · apply bot_unique
        rw [← (hab j hj).1]
        exact (T j).monotone (min_le_left _ _)
      · apply top_unique
        rw [← (hab j hj).2]
        exact (T j).monotone (le_max_left _ _)

/-- A finite-supported family spanning the ambient space carries its actual sum filtration. -/
def IncreasingFiltration.finiteFamilySum (T : ∀ i, IncreasingFiltration K (M i))
    (f : ∀ i, M i →ₗ[K] V) (S : Finset ι) (hzero : ∀ i ∉ S, f i=0)
    (hcover : (⨆ i, LinearMap.range (f i))=⊤) : IncreasingFiltration K V where
  step n := ⨆ i, ((T i).step n).map (f i)
  monotone := by
    intro a b hab
    exact iSup_mono fun i => Submodule.map_mono ((T i).monotone hab)
  bounded := by
    obtain ⟨a,b,hab⟩ := increasing_common_bounds T S
    refine ⟨a,b,?_,?_⟩
    · apply eq_bot_iff.mpr
      refine iSup_le fun i => ?_
      by_cases hi : i∈S
      · rw [(hab i hi).1,Submodule.map_bot]
      · rw [hzero i hi,Submodule.map_zero]
    · apply top_unique
      rw [← hcover]
      refine iSup_le fun i => ?_
      by_cases hi : i∈S
      · have h := le_iSup (fun j => ((T j).step b).map (f j)) i
        simpa only [(hab i hi).2,Submodule.map_top] using h
      · rw [hzero i hi,LinearMap.range_zero]
        exact bot_le
/-- The actual finite-supported sum of decreasing filtrations. -/
def DecreasingFiltration.finiteFamilySum (T : ∀ i, DecreasingFiltration K (M i))
    (f : ∀ i, M i →ₗ[K] V) (S : Finset ι) (hzero : ∀ i ∉ S, f i=0)
    (hcover : (⨆ i, LinearMap.range (f i))=⊤) : DecreasingFiltration K V :=
  (IncreasingFiltration.finiteFamilySum (fun i => (T i).reverse) f S hzero hcover).reverse

@[simp] theorem decreasing_finiteFamilySum_step (T : ∀ i, DecreasingFiltration K (M i))
    (f : ∀ i, M i →ₗ[K] V) (S : Finset ι) (hzero : ∀ i ∉ S, f i=0)
    (hcover : (⨆ i, LinearMap.range (f i))=⊤) (p : ℤ) :
    (DecreasingFiltration.finiteFamilySum T f S hzero hcover).step p =
      ⨆ i, ((T i).step p).map (f i) := by
  simp [DecreasingFiltration.finiteFamilySum,IncreasingFiltration.finiteFamilySum,
    IncreasingFiltration.reverse,DecreasingFiltration.reverse]
end CodexAIGC.MixedHodge


