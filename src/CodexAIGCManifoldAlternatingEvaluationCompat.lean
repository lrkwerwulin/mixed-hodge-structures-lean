/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in CodexAIGC.UpstreamHodgeStar.LICENSE.
Authors: Sébastien Gouëzel
-/
import CodexAIGCUpstreamAlternatingBundle

/-! Prepared smooth evaluation helpers for PR43234's actual bundle evaluation.
The pinned polynomial evaluation of a linear family of multilinear maps
supplies the smoothness; no evaluation smoothness is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff

variable {𝕜 E H M F₁ F₂ ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} {s : Set M} {x : M}
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [Fintype ι]

theorem ContinuousAlternatingMap.contDiff_uncurry :
    ContDiff 𝕜 n (fun p : (F₁ [⋀^ι]→L[𝕜] F₂) × (ι → F₁) => p.1 p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜
    (𝕜 := 𝕜) (E := F₁) (F := F₂) (ι := ι)).cpolynomialAt_uncurry_of_multilinear.contDiffAt

theorem ContMDiffWithinAt.continuousAlternatingMap_apply
    {g : M → F₁ [⋀^ι]→L[𝕜] F₂} {f : ι → M → F₁}
    (hg : ContMDiffWithinAt I 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₂) n g s x)
    (hf : ∀ i, ContMDiffWithinAt I 𝓘(𝕜, F₁) n (f i) s x) :
    ContMDiffWithinAt I 𝓘(𝕜, F₂) n (fun y => g y (fun i => f i y)) s x :=
  ContDiffWithinAt.comp_contMDiffWithinAt (t := univ)
    (g := fun p : (F₁ [⋀^ι]→L[𝕜] F₂) × (ι → F₁) => p.1 p.2)
    (f := fun y : M => (g y, fun i => f i y))
    ContinuousAlternatingMap.contDiff_uncurry.contDiffWithinAt
    (hg.prodMk_space (contMDiffWithinAt_pi_space.2 hf)) (by simp)

namespace ContinuousAlternatingMap
variable {B₁ B₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
  {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
  [∀ y, AddCommGroup (E₁ y)] [∀ y, Module 𝕜 (E₁ y)]
  [∀ y, AddCommGroup (E₂ y)] [∀ y, Module 𝕜 (E₂ y)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ y, TopologicalSpace (E₁ y)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ y, TopologicalSpace (E₂ y)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

omit [Fintype ι] in
theorem inCoordinates_eq_of_mem_baseSet₂ {x₀ x : B₁} {y₀ y : B₂}
    {ϕ : E₁ x [⋀^ι]→L[𝕜] E₂ y}
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) :
    inCoordinates F₁ F₂ x₀ x y₀ y ϕ =
      (((trivializationAt F₂ E₂ y₀).continuousLinearEquivAt 𝕜 y hy : E₂ y →L[𝕜] F₂)
        |>.compContinuousAlternatingMap ϕ |>.compContinuousLinearMap
          ((trivializationAt F₁ E₁ x₀).symmL 𝕜 x : F₁ →L[𝕜] E₁ x)) := by
  ext
  simp [inCoordinates, *, Function.comp_def]

end ContinuousAlternatingMap
