import CodexAIGCKahlerComplexTypeSubspaces
import CodexAIGCRealHodgeDecomposition

/-! The actual paired-frame complex type splitting gives a genuine real
weight-one Hodge structure. Opposedness is derived from the actual basis. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

def frameTypeComponent (b : PairedFrame n M) (p : ℤ) : Submodule ℂ (Carrier M) :=
  if p = 1 then frameHolomorphicSubspace b else
    if p = 0 then frameAntiholomorphicSubspace b else ⊥

@[simp] theorem frameTypeComponent_one (b : PairedFrame n M) :
    frameTypeComponent b 1 = frameHolomorphicSubspace b := by simp [frameTypeComponent]
@[simp] theorem frameTypeComponent_zero (b : PairedFrame n M) :
    frameTypeComponent b 0 = frameAntiholomorphicSubspace b := by simp [frameTypeComponent]

theorem frameTypeComponent_other (b : PairedFrame n M) (p : ℤ) (h1 : p ≠ 1) (h0 : p ≠ 0) :
    frameTypeComponent b p = ⊥ := by simp [frameTypeComponent, h1, h0]

theorem frame_type_components_independent (b : PairedFrame n M) :
    iSupIndep (frameTypeComponent b) := by
  rw [iSupIndep_def]
  intro p
  by_cases hp1 : p = 1
  · subst p
    rw [frameTypeComponent_one]
    apply (frame_type_subspaces_isCompl b).disjoint.mono_right
    apply iSup_le
    intro q
    apply iSup_le
    intro hq1
    by_cases hq0 : q = 0
    · subst q
      rw [frameTypeComponent_zero]
    · rw [frameTypeComponent_other b q hq1 hq0]
      exact bot_le
  · by_cases hp0 : p = 0
    · subst p
      rw [frameTypeComponent_zero]
      apply (frame_type_subspaces_isCompl b).symm.disjoint.mono_right
      apply iSup_le
      intro q
      apply iSup_le
      intro hq0
      by_cases hq1 : q = 1
      · subst q
        rw [frameTypeComponent_one]
      · rw [frameTypeComponent_other b q hq1 hq0]
        exact bot_le
    · rw [frameTypeComponent_other b p hp1 hp0]
      exact disjoint_bot_left

theorem frame_type_components_span (b : PairedFrame n M) :
    (⨆ p, frameTypeComponent b p) = ⊤ := by
  apply top_unique
  have h : frameHolomorphicSubspace b ⊔ frameAntiholomorphicSubspace b ≤
      ⨆ p, frameTypeComponent b p := by
    apply sup_le
    · rw [← frameTypeComponent_one]
      exact le_iSup (frameTypeComponent b) 1
    · rw [← frameTypeComponent_zero]
      exact le_iSup (frameTypeComponent b) 0
  rw [(frame_type_subspaces_isCompl b).sup_eq_top] at h
  exact h

theorem frame_type_components_internal (b : PairedFrame n M) :
    DirectSum.IsInternal (frameTypeComponent b) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (frame_type_components_independent b) (frame_type_components_span b)

theorem frame_type_component_conjugate (b : PairedFrame n M) (p : ℤ) :
    conjSubmodule (frameTypeComponent b p) = frameTypeComponent b (1-p) := by
  by_cases h1 : p = 1
  · subst p
    simp
  · by_cases h0 : p = 0
    · subst p
      simp
    · have hh1 : 1-p ≠ 1 := by omega
      have hh0 : 1-p ≠ 0 := by omega
      rw [frameTypeComponent_other b p h1 h0,
        frameTypeComponent_other b (1-p) hh1 hh0, conjSubmodule_bot]

variable [FiniteDimensional ℝ M]

def frameHodgeDecomposition (b : PairedFrame n M) : RealHodgeDecomposition M 1 where
  component := frameTypeComponent b
  internal := frame_type_components_internal b
  conjugate := frame_type_component_conjugate b

def framePureHodgeStructure (b : PairedFrame n M) : RealPureHodgeStructure M 1 :=
  (frameHodgeDecomposition b).toPure

theorem framePureHodgeStructure_step_one (b : PairedFrame n M) :
    (framePureHodgeStructure b).hodge.step 1 = frameHolomorphicSubspace b := by
  change (⨆ r : ℤ, ⨆ (_ : 1 ≤ r), frameTypeComponent b r) = _
  apply le_antisymm
  · apply iSup_le
    intro r
    apply iSup_le
    intro hr
    by_cases h1 : r = 1
    · subst r
      rw [frameTypeComponent_one]
    · have h0 : r ≠ 0 := by omega
      rw [frameTypeComponent_other b r h1 h0]
      exact bot_le
  · rw [← frameTypeComponent_one]
    exact le_iSup_of_le 1 (le_iSup_of_le (le_refl (1 : ℤ)) le_rfl)

theorem framePureHodgeStructure_step_zero (b : PairedFrame n M) :
    (framePureHodgeStructure b).hodge.step 0 = ⊤ := by
  apply top_unique
  rw [← (frame_type_subspaces_isCompl b).sup_eq_top]
  apply sup_le
  · change frameHolomorphicSubspace b ≤ (frameHodgeDecomposition b).step 0
    have h := (frameHodgeDecomposition b).component_le_step (p := 0) (r := 1) (by omega)
    simpa only [frameHodgeDecomposition, frameTypeComponent_one] using h
  · change frameAntiholomorphicSubspace b ≤ (frameHodgeDecomposition b).step 0
    have h := (frameHodgeDecomposition b).component_le_step (p := 0) (r := 0) (le_refl 0)
    simpa only [frameHodgeDecomposition, frameTypeComponent_zero] using h

theorem framePureHodgeStructure_component_one_zero (b : PairedFrame n M) :
    (framePureHodgeStructure b).component 1 0 = frameHolomorphicSubspace b := by
  rw [(framePureHodgeStructure b).component_on_weight 1 0 (by omega),
    framePureHodgeStructure_step_one, framePureHodgeStructure_step_zero,
    conjSubmodule_top, inf_top_eq]

theorem framePureHodgeStructure_component_zero_one (b : PairedFrame n M) :
    (framePureHodgeStructure b).component 0 1 = frameAntiholomorphicSubspace b := by
  rw [(framePureHodgeStructure b).component_on_weight 0 1 (by omega),
    framePureHodgeStructure_step_zero, framePureHodgeStructure_step_one,
    frame_holomorphic_conjugate, top_inf_eq]

omit [FiniteDimensional ℝ M] in
def finiteFramePureHodgeStructure (b : PairedFrame n M) :
    letI : FiniteDimensional ℝ M := b.finiteDimensional_of_finite
    RealPureHodgeStructure M 1 := by
  letI : FiniteDimensional ℝ M := b.finiteDimensional_of_finite
  exact framePureHodgeStructure b
end CodexAIGC.MixedHodge.KahlerCovectorOperators