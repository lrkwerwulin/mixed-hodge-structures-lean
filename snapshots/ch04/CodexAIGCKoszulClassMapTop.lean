import CodexAIGCKoszulBoundaryClassMap

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

open SymmetricExteriorDifferential

/-- At the highest Koszul degree there is no outgoing differential,
and every boundary-quotient class has a kernel-cokernel representative. -/
theorem classMap_top_surjective (f : M →ₗ[ℚ] N) (q : ℕ) :
    Function.Surjective (classMap f 0 q) := by
  let B := (d f 0 q).range
  let S := (classMap f 0 q).range
  have h : S.mkQ.comp B.mkQ = 0 := by
    apply SymmetricPowerMap.tensor_ext
    intro v w
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    apply LinearMap.mem_ker.mp
    rw [S.ker_mkQ]
    let v' : Fin 0 → f.ker := Fin.elim0
    refine ⟨SymmetricPower.tprod ℚ v' ⊗ₜ[ℚ]
      exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i)), ?_⟩
    rw [classMap_generator]
    have hsym : (fun i => (v' i).val) = v := by funext i; exact Fin.elim0 i
    rw [hsym]
  intro c
  obtain ⟨z, rfl⟩ := B.mkQ_surjective c
  have hz : S.mkQ (B.mkQ z) = 0 := LinearMap.congr_fun h z
  have hmem : B.mkQ z ∈ S.mkQ.ker := LinearMap.mem_ker.mpr hz
  rw [S.ker_mkQ] at hmem
  exact hmem

#print axioms classMap_top_surjective

end CodexAIGC.KoszulCohomologyNaturality

