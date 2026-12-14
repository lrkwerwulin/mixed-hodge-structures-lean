import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Prepared/unverified analytic infrastructure. The domain X may carry a graph
norm different from the ambient Hilbert norm. No elliptic regularity, compact
resolvent construction for a geometric Laplacian, or Hodge decomposition is
asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CompactResolvent
open Module
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual inverse of inclusion plus an operator on its graph domain. -/
def resolvent (j : X →L[ℝ] E) (A : X ≃L[ℝ] E) : E →L[ℝ] E :=
  j.comp A.symm.toContinuousLinearMap

lemma resolvent_apply (j : X →L[ℝ] E) (A : X ≃L[ℝ] E) (y : E) :
    resolvent j A y = j (A.symm y) := rfl

lemma kernel_iff_resolvent_fixed (j Δ : X →L[ℝ] E)
    (hj : Function.Injective j) (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = j x + Δ x) (x : X) :
    Δ x = 0 ↔ resolvent j A (j x) = j x := by
  constructor
  · intro hx
    have ha : A x = j x := by rw [hA, hx, add_zero]
    rw [resolvent_apply, ← ha, A.symm_apply_apply]
    exact ha.symm
  · intro hx
    have ha : A.symm (j x) = x := hj hx
    have hb : j x = A x := by
      simpa only [A.apply_symm_apply] using congrArg A ha
    have hc : j x + Δ x = j x + 0 := by
      rw [← hA, ← hb, add_zero]
    exact add_left_cancel hc

/-- Actual kernel vectors give eigenvectors of the compact resolvent at one. -/
def kernelToEigenspace (j Δ : X →L[ℝ] E)
    (hj : Function.Injective j) (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = j x + Δ x) :
    LinearMap.ker Δ.toLinearMap →ₗ[ℝ]
      Module.End.eigenspace (resolvent j A).toLinearMap 1 where
  toFun x := ⟨j x, by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact (kernel_iff_resolvent_fixed j Δ hj A hA x).mp x.property⟩
  map_add' x y := by apply Subtype.ext; exact j.map_add x y
  map_smul' c x := by apply Subtype.ext; exact j.map_smul c x

lemma kernelToEigenspace_injective (j Δ : X →L[ℝ] E)
    (hj : Function.Injective j) (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = j x + Δ x) :
    Function.Injective (kernelToEigenspace j Δ hj A hA) := by
  intro x y hxy
  apply Subtype.ext
  exact hj (congrArg Subtype.val hxy)

lemma kernelToEigenspace_surjective (j Δ : X →L[ℝ] E)
    (hj : Function.Injective j) (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = j x + Δ x) :
    Function.Surjective (kernelToEigenspace j Δ hj A hA) := by
  intro y
  have hy : j (A.symm (y : E)) = (y : E) := by
    have he := Module.End.mem_eigenspace_iff.mp y.property
    change j (A.symm (y : E)) = (1 : ℝ) • (y : E) at he
    simpa only [one_smul] using he
  have hz : Δ (A.symm (y : E)) = 0 := by
    have hh : j (A.symm (y : E)) + Δ (A.symm (y : E)) =
        j (A.symm (y : E)) + 0 := by
      rw [← hA, A.apply_symm_apply, hy, add_zero]
    exact add_left_cancel hh
  refine ⟨⟨A.symm (y : E), hz⟩, ?_⟩
  apply Subtype.ext
  exact hy

/-- The kernel/eigenspace dictionary is an actual linear equivalence. -/
def kernelEigenspaceEquiv (j Δ : X →L[ℝ] E)
    (hj : Function.Injective j) (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = j x + Δ x) :
    LinearMap.ker Δ.toLinearMap ≃ₗ[ℝ]
      Module.End.eigenspace (resolvent j A).toLinearMap 1 :=
  LinearEquiv.ofBijective (kernelToEigenspace j Δ hj A hA)
    ⟨kernelToEigenspace_injective j Δ hj A hA,
      kernelToEigenspace_surjective j Δ hj A hA⟩

/-- Finiteness is a consequence of genuine compactness at the nonzero
resolvent eigenvalue, rather than an assumption about harmonic vectors. -/
theorem finiteDimensional_kernel_of_compact_resolvent [CompleteSpace E] (j Δ : X →L[ℝ] E)
    (hj : Function.Injective j) (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = j x + Δ x)
    (hcompact : IsCompactOperator (resolvent j A)) :
    FiniteDimensional ℝ (LinearMap.ker Δ.toLinearMap) := by
  letI := (resolvent j A).finite_dimensional_eigenspace hcompact 1 one_ne_zero
  exact FiniteDimensional.of_injective (kernelToEigenspace j Δ hj A hA)
    (kernelToEigenspace_injective j Δ hj A hA)

end CodexAIGC.MixedHodge.CompactResolvent





