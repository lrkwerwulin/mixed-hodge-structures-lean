import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-! The eigenspace of a genuinely diagonal basis is the span of the
basis vectors with the specified eigenvalue. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]

theorem eigenbasis_eigenspace_eq_span (b : Module.Basis ι K V) (f : Module.End K V)
    (ν : ι → K) (hf : ∀ i, f (b i) = ν i • b i) (μ : K) :
    f.eigenspace μ = Submodule.span K (b '' {i | ν i = μ}) := by
  have hcoord (i : ι) : (b.coord i).comp f = ν i • b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, hf, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    by_cases h : i = j
    · subst j
      simp
    · simp [Ne.symm h]
  apply le_antisymm
  · intro x hx
    have he : f x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : ν i = μ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hc : ν i * b.coord i x = μ * b.coord i x := by
        have h := congrArg (fun y => b.coord i y) he
        simp only [map_smul, smul_eq_mul] at h
        change ((b.coord i).comp f) x = μ * b.coord i x at h
        rw [hcoord, LinearMap.smul_apply, smul_eq_mul] at h
        exact h
      have hz : b.coord i x = 0 := by
        rcases (mul_eq_mul_right_iff.mp hc) with h | h
        · exact False.elim (hi h)
        · exact h
      change b.repr x i • b i ∈ _
      change b.coord i x • b i ∈ _
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    rw [hf, hi]

end CodexAIGC.MixedHodge