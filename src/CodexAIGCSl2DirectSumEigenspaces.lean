import CodexAIGCSl2FiniteSpectrum
import Mathlib.Algebra.DirectSum.Module

/-! Actual eigenspaces commute with algebraic direct sums of operators. -/
noncomputable section
open DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {ι : Type*} {M : ι → Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℝ (M i)]

def directSumEigenspaceEquiv (B : ∀ i,Module.End ℝ (M i)) (μ : ℝ) :
    (⨁ i,(B i).eigenspace μ) ≃ₗ[ℝ] Module.End.eigenspace (DirectSum.lmap B) μ := by
  let f := DirectSum.lmap (fun i => ((B i).eigenspace μ).subtype)
  have hi : Function.Injective f := (DirectSum.lmap_injective _).mpr (fun _ => Subtype.val_injective)
  have heq : LinearMap.range f=Module.End.eigenspace (DirectSum.lmap B) μ := by
    rw [DirectSum.range_lmap]
    ext x
    simp only [Submodule.mem_comap,Submodule.mem_pi,Set.mem_univ,forall_const,Submodule.range_subtype]
    change (∀ i,x i∈(B i).eigenspace μ) ↔ x∈Module.End.eigenspace (DirectSum.lmap B) μ
    constructor
    · intro hx
      apply Module.End.mem_eigenspace_iff.mpr
      ext i
      exact Module.End.mem_eigenspace_iff.mp (hx i)
    · intro hx i
      apply Module.End.mem_eigenspace_iff.mpr
      have h := congrArg (fun y : ⨁ i,M i => y i) (Module.End.mem_eigenspace_iff.mp hx)
      exact h
  exact (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ heq)

@[simp] theorem directSumEigenspaceEquiv_apply (B : ∀ i,Module.End ℝ (M i)) (μ : ℝ)
    (v : ⨁ i,(B i).eigenspace μ) (i : ι) :
    ((directSumEigenspaceEquiv B μ v : ⨁ i,M i) i : M i)=(v i : M i) := rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz


