/-
Copyright (c) 2023, 2024 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in CodexAIGC.UpstreamHodgeStar.LICENSE.
Authors: Yury Kudryashov, Heather Macbeth, Sébastien Gouëzel
-/
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Compatibility helpers for the alternating-bundle construction in mathlib
PR 43234, head 7acadec673a9d17f694684bb76765d12e86c4bab.
The source identities are from that head's Alternating/Basic and Topology files;
the continuous permutation map uses the already pinned norm isometry. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Fintype ι] [DecidableEq ι]

theorem ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap
    (f : E [⋀^ι]→L[𝕜] F) :
    f.toContinuousMultilinearMap.alternatization = (Fintype.card ι).factorial • f := by
  ext v
  have h : MultilinearMap.alternatization f.toAlternatingMap.toMultilinearMap v =
      ((Fintype.card ι).factorial • f.toAlternatingMap) v := by
    rw [AlternatingMap.coe_alternatization f.toAlternatingMap]
  simp only [MultilinearMap.alternatization_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, Function.comp_def,
    MultilinearMap.domDomCongr_apply, AlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply] at h ⊢
  change (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • f (v ∘ σ)) =
    (Fintype.card ι).factorial • f v at h
  change (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • f (v ∘ σ)) =
    (Fintype.card ι).factorial • f v
  exact h

def ContinuousMultilinearMap.alternatizationL :
    ContinuousMultilinearMap 𝕜 (fun _ : ι => E) F →L[𝕜] (E [⋀^ι]→L[𝕜] F) where
  toFun g := ContinuousMultilinearMap.alternatization g
  map_add' g h := map_add _ g h
  map_smul' c g := by
    ext v
    simp only [ContinuousMultilinearMap.alternatization_apply_apply,
      ContinuousAlternatingMap.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => (smul_comm _ _ _).symm
  cont := by
    refine continuous_induced_rng.mpr ?_
    simp only [Function.comp_def,
      ContinuousMultilinearMap.alternatization_apply_toContinuousMultilinearMap]
    refine continuous_finsetSum _ fun σ _ => ?_
    exact (continuous_zsmul _).comp
      (ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E F σ).continuous
