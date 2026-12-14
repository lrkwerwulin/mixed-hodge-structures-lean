/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in CodexAIGC.UpstreamHodgeStar.LICENSE.
Authors: Sébastien Gouëzel
-/
import CodexAIGCManifoldAlternatingEvaluationCompat

/-! Prepared selected smooth evaluation proofs from mathlib PR43234,
head 7acadec673a9d17f694684bb76765d12e86c4bab. Actual compilation is pending.
Only the smooth statements are retained; no new derivative API is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter ContinuousAlternatingMap Pretrivialization FiberBundle
open scoped Manifold Bundle Topology ContDiff

section
variable {𝕜 F₁ F₂ B₁ B₂ M ι : Type*} [Fintype ι]
  {E₁ : B₁ → Type*} {E₂ : B₂ → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB₁ : Type*}
  [NormedAddCommGroup EB₁] [NormedSpace 𝕜 EB₁] {HB₁ : Type*} [TopologicalSpace HB₁]
  {IB₁ : ModelWithCorners 𝕜 EB₁ HB₁} [TopologicalSpace B₁] [ChartedSpace HB₁ B₁]
  {EB₂ : Type*}
  [NormedAddCommGroup EB₂] [NormedSpace 𝕜 EB₂] {HB₂ : Type*} [TopologicalSpace HB₂]
  {IB₂ : ModelWithCorners 𝕜 EB₂ HB₂} [TopologicalSpace B₂] [ChartedSpace HB₂ B₂]
  {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {n : WithTop ℕ∞} [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {b₁ : M → B₁} {b₂ : M → B₂} {m₀ : M}
  {ϕ : Π (m : M), E₁ (b₁ m) [⋀^ι]→L[𝕜] E₂ (b₂ m)} {v : ι → Π (m : M), E₁ (b₁ m)} {s : Set M}

lemma ContMDiffWithinAt.continuousAlternatingMap_apply_of_inCoordinates
    (hϕ : ContMDiffWithinAt IM 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₂) n
      (fun m ↦ inCoordinates F₁ F₂ (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) s m₀)
    (hv : ∀ i, ContMDiffWithinAt IM (IB₁.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ (v i m : TotalSpace F₁ E₁)) s m₀)
    (hb₂ : ContMDiffWithinAt IM IB₂ n b₂ s m₀) :
    ContMDiffWithinAt IM (IB₂.prod 𝓘(𝕜, F₂)) n
      (fun m ↦ (ϕ m (fun i ↦ v i m) : TotalSpace F₂ E₂)) s m₀ := by
  rw [← contMDiffWithinAt_insert_self] at hϕ hb₂ ⊢
  replace hv : ∀ i, ContMDiffWithinAt IM (IB₁.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ (v i m : TotalSpace F₁ E₁)) (insert m₀ s) m₀ := by
    intro i
    rw [contMDiffWithinAt_insert_self]
    exact hv i
  simp_rw [contMDiffWithinAt_totalSpace] at hv ⊢
  refine ⟨hb₂, ?_⟩
  apply (ContMDiffWithinAt.continuousAlternatingMap_apply hϕ
    (fun i ↦ (hv i).2)).congr_of_eventuallyEq_of_mem ?_ (mem_insert m₀ s)
  have A' : ∀ᶠ m in 𝓝[insert m₀ s] m₀, b₂ m ∈ (trivializationAt F₂ E₂ (b₂ m₀)).baseSet := by
      apply hb₂.continuousWithinAt
      apply (trivializationAt F₂ E₂ (b₂ m₀)).open_baseSet.mem_nhds
      exact FiberBundle.mem_baseSet_trivializationAt' (b₂ m₀)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · filter_upwards [A'] with m h'm
    rw [inCoordinates_eq_of_mem_baseSet₂ h'm]
    simp only [compContinuousLinearMap_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearEquivAt_apply,
      Function.comp_apply]
    congr
    ext i
    exact hι.elim i
  · have A : ∀ᶠ m in 𝓝[insert m₀ s] m₀, b₁ m ∈ (trivializationAt F₁ E₁ (b₁ m₀)).baseSet := by
      apply (hv i₀).1.continuousWithinAt
      apply (trivializationAt F₁ E₁ (b₁ m₀)).open_baseSet.mem_nhds
      exact FiberBundle.mem_baseSet_trivializationAt' (b₁ m₀)
    filter_upwards [A, A'] with m hm h'm
    rw [inCoordinates_eq _ _ hm h'm]
    simp only [compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
      Trivialization.continuousLinearEquivAt_symm_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Trivialization.continuousLinearEquivAt_apply, Function.comp_apply]
    congr
    ext i
    simp [*]

lemma ContMDiffAt.continuousAlternatingMap_apply_of_inCoordinates
    (hϕ : ContMDiffAt IM 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₂) n
      (fun m ↦ inCoordinates F₁ F₂ (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) m₀)
    (hv : ∀ i, ContMDiffAt IM (IB₁.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ (v i m : TotalSpace F₁ E₁)) m₀)
    (hb₂ : ContMDiffAt IM IB₂ n b₂ m₀) :
    ContMDiffAt IM (IB₂.prod 𝓘(𝕜, F₂)) n
      (fun m ↦ (ϕ m (fun i ↦ v i m) : TotalSpace F₂ E₂)) m₀ := by
  simp_rw [← contMDiffWithinAt_univ] at hϕ hv hb₂ ⊢
  exact ContMDiffWithinAt.continuousAlternatingMap_apply_of_inCoordinates hϕ hv hb₂

end

section
variable {𝕜 B F₁ F₂ M ι : Type*} [Fintype ι] [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  {E₁ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB : Type*}
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {b : M → B} {v : ι → Π x, E₁ (b x)} {s : Set M} {x : M}
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {ϕ : Π x, (E₁ (b x) [⋀^ι]→L[𝕜] E₂ (b x))}

lemma ContMDiffWithinAt.continuousAlternatingMap_bundle_apply
    (hϕ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₂)) n
      (fun m ↦ TotalSpace.mk' (F₁ [⋀^ι]→L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x [⋀^ι]→L[𝕜] E₂ x))
        (b m) (ϕ m)) s x)
    (hv : ∀ i, ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ TotalSpace.mk' F₁ (b m) (v i m)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂)) n
      (fun m ↦ TotalSpace.mk' F₂ (b m) (ϕ m (fun i ↦ v i m))) s x := by
  simp only [contMDiffWithinAt_continuousAlternatingMap_bundle] at hϕ
  exact hϕ.2.continuousAlternatingMap_apply_of_inCoordinates hv hϕ.1

lemma ContMDiffAt.continuousAlternatingMap_bundle_apply
    (hϕ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₂)) n
      (fun m ↦ TotalSpace.mk' (F₁ [⋀^ι]→L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x [⋀^ι]→L[𝕜] E₂ x))
        (b m) (ϕ m)) x)
    (hv : ∀ i, ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ TotalSpace.mk' F₁ (b m) (v i m)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂)) n
      (fun m ↦ TotalSpace.mk' F₂ (b m) (ϕ m (fun i ↦ v i m))) x :=
  ContMDiffWithinAt.continuousAlternatingMap_bundle_apply hϕ hv

lemma ContMDiffOn.continuousAlternatingMap_bundle_apply
    (hϕ : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₂)) n
      (fun m ↦ TotalSpace.mk' (F₁ [⋀^ι]→L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x [⋀^ι]→L[𝕜] E₂ x))
        (b m) (ϕ m)) s)
    (hv : ∀ i, ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ TotalSpace.mk' F₁ (b m) (v i m)) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂)) n
      (fun m ↦ TotalSpace.mk' F₂ (b m) (ϕ m (fun i ↦ v i m))) s :=
  fun x hx ↦ (hϕ x hx).continuousAlternatingMap_bundle_apply (fun i ↦ hv i x hx)

lemma ContMDiff.continuousAlternatingMap_bundle_apply
    (hϕ : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₂)) n
      (fun m ↦ TotalSpace.mk' (F₁ [⋀^ι]→L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x [⋀^ι]→L[𝕜] E₂ x))
        (b m) (ϕ m)))
    (hv : ∀ i, ContMDiff IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ TotalSpace.mk' F₁ (b m) (v i m))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₂)) n
      (fun m ↦ TotalSpace.mk' F₂ (b m) (ϕ m (fun i ↦ v i m))) :=
  fun x ↦ (hϕ x).continuousAlternatingMap_bundle_apply (fun i ↦ hv i x)

end
