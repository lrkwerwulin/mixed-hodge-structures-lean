/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in CodexAIGC.UpstreamHodgeStar.LICENSE.
Authors: Sébastien Gouëzel
-/
import CodexAIGCAlternatingPullbackSmoothness
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Selected actual proofs from mathlib PR43234,
head 7acadec673a9d17f694684bb76765d12e86c4bab.
The pinned smoothness lemma replaces the upstream polynomial API. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
variable {𝕜 E H M F₁ F₂ F₃ F₄ ι : Type*}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} {s : Set M} {x : M}
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  [NormedAddCommGroup F₄] [NormedSpace 𝕜 F₄] [Fintype ι]

theorem ContMDiffWithinAt.compContinuousLinearMapCLM [CharZero 𝕜]
    {f : M → F₁ →L[𝕜] F₂}
    (hf : ContMDiffWithinAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) n f s x) :
    ContMDiffWithinAt I 𝓘(𝕜, (F₂ [⋀^ι]→L[𝕜] F₃) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₃)) n
      (fun y => ContinuousAlternatingMap.compContinuousLinearMapCLM (f y) :
        M → (F₂ [⋀^ι]→L[𝕜] F₃) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₃)) s x :=
  ContDiff.comp_contMDiffWithinAt
    (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM n) hf

theorem ContMDiffWithinAt.compContinuousAlternatingMapCLM
    {f : M → F₂ →L[𝕜] F₃}
    (hf : ContMDiffWithinAt I 𝓘(𝕜, F₂ →L[𝕜] F₃) n f s x) :
    ContMDiffWithinAt I 𝓘(𝕜, (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₃)) n
      (fun y => ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 F₁ F₂ F₃ ι (f y)) s x :=
  by
    have hL : IsBoundedLinearMap 𝕜 (fun g : F₂ →L[𝕜] F₃ =>
        ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 F₁ F₂ F₃ ι g) := by
      refine ⟨⟨?_,?_⟩,1,zero_lt_one,?_⟩
      · intro g h
        ext α v
        rfl
      · intro c g
        ext α v
        rfl
      · intro g
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) ?_
        intro α
        exact ContinuousLinearMap.norm_compContinuousAlternatingMap_le g α
    exact hL.contDiff.comp_contMDiffWithinAt hf

theorem ContMDiffWithinAt.continuousAlternatingMapCongr [CharZero 𝕜]
    {f : M → F₁ ≃L[𝕜] F₂} {g : M → F₃ ≃L[𝕜] F₄}
    (hf : ContMDiffWithinAt I 𝓘(𝕜, F₂ →L[𝕜] F₁) n
      (fun y => ((f y).symm : F₂ →L[𝕜] F₁)) s x)
    (hg : ContMDiffWithinAt I 𝓘(𝕜, F₃ →L[𝕜] F₄) n
      (fun y => (g y : F₃ →L[𝕜] F₄)) s x) :
    ContMDiffWithinAt I 𝓘(𝕜, (F₁ [⋀^ι]→L[𝕜] F₃) →L[𝕜] (F₂ [⋀^ι]→L[𝕜] F₄)) n
      (fun y => (ContinuousLinearEquiv.continuousAlternatingMapCongr (f y) (g y) (ι := ι) :
        (F₁ [⋀^ι]→L[𝕜] F₃) →L[𝕜] (F₂ [⋀^ι]→L[𝕜] F₄))) s x := by
  simp_rw [ContinuousLinearEquiv.coe_continuousAlternatingMapCongr]
  exact hg.compContinuousAlternatingMapCLM.clm_comp hf.compContinuousLinearMapCLM

theorem ContMDiffOn.continuousAlternatingMapCongr [CharZero 𝕜]
    {f : M → F₁ ≃L[𝕜] F₂} {g : M → F₃ ≃L[𝕜] F₄}
    (hf : ContMDiffOn I 𝓘(𝕜, F₂ →L[𝕜] F₁) n
      (fun y => ((f y).symm : F₂ →L[𝕜] F₁)) s)
    (hg : ContMDiffOn I 𝓘(𝕜, F₃ →L[𝕜] F₄) n
      (fun y => (g y : F₃ →L[𝕜] F₄)) s) :
    ContMDiffOn I 𝓘(𝕜, (F₁ [⋀^ι]→L[𝕜] F₃) →L[𝕜] (F₂ [⋀^ι]→L[𝕜] F₄)) n
      (fun y => (ContinuousLinearEquiv.continuousAlternatingMapCongr (f y) (g y) (ι := ι) :
        (F₁ [⋀^ι]→L[𝕜] F₃) →L[𝕜] (F₂ [⋀^ι]→L[𝕜] F₄))) s :=
  fun y hy => (hf y hy).continuousAlternatingMapCongr (hg y hy)
