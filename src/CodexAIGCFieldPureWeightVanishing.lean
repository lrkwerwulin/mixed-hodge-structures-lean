import CodexAIGCFieldWeilOperator

/-! Actual filtration-preserving maps from higher to lower pure weight
vanish over every real coefficient field. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k l : ℤ}

theorem fieldHigherWeight_preserving_map_eq_zero (H : FieldPureHodgeStructure K V k)
    (G : FieldPureHodgeStructure K U l) (f : V →ₗ[K] U)
    (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ)) (hweight : l < k) : f = 0 := by
  have hc : f.baseChange ℂ = 0 := by
    apply H.linearMap_ext_components
    intro p x
    have hp : f.baseChange ℂ (x : Carrier (K:=K) V) ∈ G.hodge.step p :=
      hf p ⟨x,H.component_le_step p (k-p) x.property,rfl⟩
    have hq : f.baseChange ℂ (x : Carrier (K:=K) V) ∈ conjSubmodule (G.hodge.step (k-p)) := by
      rw [mem_conjSubmodule,← baseChange_conj]
      exact hf (k-p) ⟨conj x,
        (mem_conjSubmodule _ _).mp (H.component_le_conj_step p (k-p) x.property),rfl⟩
    have hle : conjSubmodule (G.hodge.step (k-p)) ≤
        conjSubmodule (G.hodge.step (l-p+1)) :=
      Submodule.map_mono (G.hodge.antitone (by omega))
    exact Submodule.disjoint_def.mp (G.opposed p).disjoint _ hp (hle hq)
  apply LinearMap.ext
  intro x
  have ht := congrArg (fun t => t ((1 : ℂ) ⊗ₜ[K] x)) hc
  apply Module.Flat.tensorProduct_mk_injective (R:=K) (M:=U) (S:=ℂ)
  simpa using ht

end CodexAIGC.MixedHodge
