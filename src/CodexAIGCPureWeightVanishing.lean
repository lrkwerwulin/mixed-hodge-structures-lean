import CodexAIGCWeilOperator

/-! Filtration-preserving maps from higher pure weight to lower pure weight vanish. -/
noncomputable section

namespace CodexAIGC.MixedHodge

open Complexification

variable {V U : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  {k l : ℤ}

/-- The weight argument needed for higher spectral sequence differentials. -/
theorem higherWeight_preserving_map_eq_zero (H : PureHodgeStructure V k)
    (G : PureHodgeStructure U l) (f : V →ₗ[ℚ] U)
    (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ)) (hweight : l < k) : f = 0 := by
  have hc : f.baseChange ℂ = 0 := by
    apply H.linearMap_ext_components
    intro p x
    have hp : f.baseChange ℂ (x : Carrier V) ∈ G.hodge.step p :=
      hf p ⟨x, H.component_le_step p (k-p) x.property, rfl⟩
    have hq : f.baseChange ℂ (x : Carrier V) ∈ conjSubmodule (G.hodge.step (k-p)) := by
      rw [mem_conjSubmodule, ← baseChange_conj]
      exact hf (k-p) ⟨conj x,
        (mem_conjSubmodule _ _).mp (H.component_le_conj_step p (k-p) x.property), rfl⟩
    have hle : conjSubmodule (G.hodge.step (k-p)) ≤
        conjSubmodule (G.hodge.step (l-p+1)) :=
      Submodule.map_mono (G.hodge.antitone (by omega))
    exact Submodule.disjoint_def.mp (G.opposed p).disjoint _ hp (hle hq)
  apply LinearMap.ext
  intro x
  have ht := congrArg (fun t => t ((1 : ℂ) ⊗ₜ[ℚ] x)) hc
  apply Module.Flat.tensorProduct_mk_injective (R := ℚ) (M := U) (S := ℂ)
  simpa using ht

end CodexAIGC.MixedHodge
