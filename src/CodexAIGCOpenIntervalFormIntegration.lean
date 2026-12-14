import CodexAIGCManifoldPathIntegrationFTC
import CodexAIGCModelOpenFormExteriorDerivative
import CodexAIGCLocalZeroFormFunctionDictionary

/-! Integration on an open interval neighborhood needs smoothness only
on that neighborhood. Zero extensions outside it are used as measurable
representatives; no globally smooth extension is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms

def openIntervalFormCoefficient (U : Opens ℝ)
    (α : SmoothForm (M := U) 𝓘(ℝ, ℝ) 1) : ℝ → ℝ :=
  fun t => modelNativeFormExtension U 1 α t (fun _ => 1)

def openIntervalFormIntegral (U : Opens ℝ)
    (α : SmoothForm (M := U) 𝓘(ℝ, ℝ) 1) : ℝ :=
  ∫ t in (0 : ℝ)..1, openIntervalFormCoefficient U α t

def openIntervalZeroValue (U : Opens ℝ)
    (α : SmoothForm (M := U) 𝓘(ℝ, ℝ) 0) : ℝ → ℝ :=
  rawZeroFormScalar (modelNativeFormToRaw U 0 α)

theorem openIntervalZeroValue_hasDerivAt (U : Opens ℝ)
    (α : SmoothForm (M := U) 𝓘(ℝ, ℝ) 0) (t : ℝ) (ht : t ∈ U) :
    HasDerivAt (openIntervalZeroValue U α)
      (openIntervalFormCoefficient U (exteriorDerivative 𝓘(ℝ, ℝ) α) t) t := by
  have hf := rawZeroFormScalar_contDiffOn (modelNativeFormToRaw U 0 α)
  have hd := (hf.contDiffAt (U.isOpen.mem_nhds ht)).differentiableAt (by simp)
  have he := modelNativeExteriorDerivative_value U 0 α ⟨t,ht⟩
  have hraw := rawZeroForm_eq_from_scalar (modelNativeFormToRaw U 0 α)
  have hform : modelNativeFormExtension U 0 α =
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0)
        (openIntervalZeroValue U α x) := hraw
  rw [hform, extDerivWithin_constOfIsEmpty _
    (U.isOpen.uniqueDiffOn t ht), fderivWithin_of_isOpen U.isOpen ht] at he
  have hcoeff := congrArg (fun η : ℝ [⋀^Fin 1]→L[ℝ] ℝ => η (fun _ => 1)) he
  have hd' := hd.hasFDerivAt.hasDerivAt
  have hc : openIntervalFormCoefficient U (exteriorDerivative 𝓘(ℝ, ℝ) α) t =
      fderiv ℝ (openIntervalZeroValue U α) t 1 := by
    change modelNativeFormExtension U 1 _ t (fun _ => 1) = _
    rw [show modelNativeFormExtension U 1 _ t = exteriorDerivative 𝓘(ℝ, ℝ) α ⟨t,ht⟩
      from modelNativeFormExtension_apply U 1 _ ⟨t,ht⟩]
    convert hcoeff using 1
    rfl
  rw [hc]
  exact hd'

theorem openIntervalFormCoefficient_continuousOn (U : Opens ℝ)
    (α : SmoothForm (M := U) 𝓘(ℝ, ℝ) 1) :
    ContinuousOn (openIntervalFormCoefficient U α) U :=
  (ContinuousAlternatingMap.apply ℝ ℝ ℝ (fun _ : Fin 1 => (1 : ℝ))).continuous.comp_continuousOn
    (modelNativeFormExtension_contDiffOn U 1 α).continuousOn

theorem openIntervalFormIntegral_exact (U : Opens ℝ) (hU : Icc (0 : ℝ) 1 ⊆ U)
    (α : SmoothForm (M := U) 𝓘(ℝ, ℝ) 0) :
    openIntervalFormIntegral U (exteriorDerivative 𝓘(ℝ, ℝ) α) =
      openIntervalZeroValue U α 1 - openIntervalZeroValue U α 0 := by
  have hc := (rawZeroFormScalar_contDiffOn (modelNativeFormToRaw U 0 α)).continuousOn.mono hU
  have hi := ((openIntervalFormCoefficient_continuousOn U
    (exteriorDerivative 𝓘(ℝ, ℝ) α)).mono hU).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) zero_le_one
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun t ht => openIntervalZeroValue_hasDerivAt U α t (hU (Ioo_subset_Icc_self ht))) hi

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
