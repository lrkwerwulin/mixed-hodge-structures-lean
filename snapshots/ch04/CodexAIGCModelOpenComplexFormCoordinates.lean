import CodexAIGCModelOpenFormExteriorDerivative
import CodexAIGCManifoldComplexExteriorDerivativeDictionary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

namespace CodexAIGC.ModelOpenComplexFormCoordinates

open MixedHodge.ManifoldDifferentialForms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev CoordForm (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℂ

open scoped Classical in
/-- Extend the pointwise coefficient function of a native form by zero
outside the model-space open. -/
def extension (U : Opens E) (n : ℕ) (a : SmoothComplexForm (M := U) 𝓘(ℝ,E) n) :
    E → CoordForm (E := E) n :=
  fun z => if hz : z ∈ U then a ⟨z,hz⟩ else 0

theorem extension_value (U : Opens E) (n : ℕ)
    (a : SmoothComplexForm (M := U) 𝓘(ℝ,E) n) (z : U) :
    extension U n a z.val = a z := by
  classical
  simp only [extension,dif_pos z.property]

private theorem chart_value (U : Opens E) (n : ℕ)
    (a : SmoothComplexForm (M := U) 𝓘(ℝ,E) n) (y z : U) :
    coefficientChartCoefficients 𝓘(ℝ,E) a y z.val = a z := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply Complex.ext
  · have h := (complexChartCoefficients_realPart 𝓘(ℝ,E) a y z.val).symm.trans
      (modelOpen_chartCoefficients_value U n (complexFormParts 𝓘(ℝ,E) n a).1 y z.val z.property)
    exact congrArg (fun b => b v) h
  · have h := (complexChartCoefficients_imagPart 𝓘(ℝ,E) a y z.val).symm.trans
      (modelOpen_chartCoefficients_value U n (complexFormParts 𝓘(ℝ,E) n a).2 y z.val z.property)
    exact congrArg (fun b => b v) h

/-- These are actual smooth coefficients on the entire chosen model-space open. -/
theorem extension_smooth (U : Opens E) (n : ℕ)
    (a : SmoothComplexForm (M := U) 𝓘(ℝ,E) n) :
    ContDiffOn ℝ ∞ (extension U n a) U := by
  intro z hz
  let y : U := ⟨z,hz⟩
  have hs := coefficientChartCoefficients_contDiffOn 𝓘(ℝ,E) a y
  rw [modelOpen_extChartAt_target] at hs
  have hEq : extension U n a =ᶠ[𝓝 z] coefficientChartCoefficients 𝓘(ℝ,E) a y := by
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    exact (extension_value U n a ⟨w,hw⟩).trans (chart_value U n a y ⟨w,hw⟩).symm
  exact ((hs.contDiffAt (U.isOpen.mem_nhds hz)).congr_of_eventuallyEq hEq).contDiffWithinAt

/-- In the actual model coordinates the native derivative is the usual exterior derivative. -/
theorem extension_exterior (U : Opens E) (n : ℕ)
    (a : SmoothComplexForm (M := U) 𝓘(ℝ,E) n) (z : U) :
    extDeriv (extension U n a) z.val = complexExteriorDerivative 𝓘(ℝ,E) a z := by
  have hz : z.val ∈ (extChartAt 𝓘(ℝ,E) z).target := by
    rw [modelOpen_extChartAt_target]
    exact z.property
  have hd := complexChartCoefficients_exteriorDerivative 𝓘(ℝ,E) a z z.val hz
  rw [modelOpen_extChartAt_target,
    chart_value U (n+1) (complexExteriorDerivative 𝓘(ℝ,E) a) z z] at hd
  have hEq : EqOn (coefficientChartCoefficients 𝓘(ℝ,E) a z) (extension U n a) U := by
    intro y hy
    exact (chart_value U n a z ⟨y,hy⟩).trans (extension_value U n a ⟨y,hy⟩).symm
  calc
    _ = extDerivWithin (extension U n a) U z.val := by
      simp only [extDeriv,extDerivWithin,fderivWithin_of_isOpen U.isOpen z.property]
    _ = _ := (extDerivWithin_congr' hEq z.property).symm.trans hd.symm

/-- A smooth complex-valued coefficient function gives a native form
on the same open subset without an extension theorem across its boundary. -/
def realize (U : Opens E) (n : ℕ) (a : E → CoordForm (E := E) n)
    (ha : ContDiffOn ℝ ∞ a U) : SmoothComplexForm (M := U) 𝓘(ℝ,E) n :=
  let R := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin n) Complex.reCLM
  let J := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin n) Complex.imCLM
  let aR : MixedHodge.LocalDifferentialForms.SmoothFormOnRaw E U n :=
    ⟨fun z => R (a z),R.contDiff.comp_contDiffOn ha⟩
  let aJ : MixedHodge.LocalDifferentialForms.SmoothFormOnRaw E U n :=
    ⟨fun z => J (a z),J.contDiff.comp_contDiffOn ha⟩
  complexFormFromParts 𝓘(ℝ,E) n (modelRawFormToNative U n aR,modelRawFormToNative U n aJ)

theorem realize_value (U : Opens E) (n : ℕ) (a : E → CoordForm (E := E) n)
    (ha : ContDiffOn ℝ ∞ a U) (z : U) :
    realize U n a ha z = a z.val := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [realize,complexFormFromParts_apply,modelRawFormToNative_apply]
  change ((a z.val v).re : ℂ) + Complex.I * ((a z.val v).im : ℂ) = a z.val v
  rw [mul_comm]
  exact Complex.re_add_im _

theorem realize_exterior (U : Opens E) (n : ℕ) (a : E → CoordForm (E := E) n)
    (ha : ContDiffOn ℝ ∞ a U) (z : U) :
    complexExteriorDerivative 𝓘(ℝ,E) (realize U n a ha) z = extDeriv a z.val := by
  rw [← extension_exterior]
  have hEq : extension U n (realize U n a ha) =ᶠ[𝓝 z.val] a := by
    filter_upwards [U.isOpen.mem_nhds z.property] with y hy
    exact (extension_value U n (realize U n a ha) ⟨y,hy⟩).trans (realize_value U n a ha ⟨y,hy⟩)
  exact hEq.extDeriv_eq

#print axioms extension_smooth
#print axioms extension_exterior
#print axioms realize_exterior

end CodexAIGC.ModelOpenComplexFormCoordinates
