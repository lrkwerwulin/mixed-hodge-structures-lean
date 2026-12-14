import CodexAIGCManifoldComplexExteriorDerivative
import CodexAIGCManifoldCoefficientChartDictionary
import CodexAIGCExteriorDerivativePostcomposition

/-! The reconstructed complex-valued global derivative agrees with the
actual native exterior derivative of its complex-valued chart coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
theorem complexChartCoefficients_realPart {n : ℕ}
    (α : SmoothComplexForm (M := M) I n) (x₀ : M) (z : E) :
    chartCoefficients I (complexFormParts I n α).1 x₀ z =
      Complex.reCLM.compContinuousAlternatingMap (coefficientChartCoefficients I α x₀ z) :=
  coefficientChartCoefficients_postcompose I Complex.reCLM α x₀ z

omit [I.Boundaryless] in
theorem complexChartCoefficients_imagPart {n : ℕ}
    (α : SmoothComplexForm (M := M) I n) (x₀ : M) (z : E) :
    chartCoefficients I (complexFormParts I n α).2 x₀ z =
      Complex.imCLM.compContinuousAlternatingMap (coefficientChartCoefficients I α x₀ z) :=
  coefficientChartCoefficients_postcompose I Complex.imCLM α x₀ z

theorem complexExteriorDerivative_realPart {n : ℕ}
    (α : SmoothComplexForm (M := M) I n) :
    (complexFormParts I (n+1) (complexExteriorDerivative I α)).1 =
      exteriorDerivative I (complexFormParts I n α).1 :=
  congrArg Prod.fst (complexExteriorDerivative_parts I α)

theorem complexExteriorDerivative_imagPart {n : ℕ}
    (α : SmoothComplexForm (M := M) I n) :
    (complexFormParts I (n+1) (complexExteriorDerivative I α)).2 =
      exteriorDerivative I (complexFormParts I n α).2 :=
  congrArg Prod.snd (complexExteriorDerivative_parts I α)

theorem complexChartCoefficients_exteriorDerivative {n : ℕ}
    (α : SmoothComplexForm (M := M) I n) (x₀ : M) (z : E)
    (hz : z ∈ (extChartAt I x₀).target) :
    coefficientChartCoefficients I (complexExteriorDerivative I α) x₀ z =
      extDerivWithin (coefficientChartCoefficients I α x₀) (extChartAt I x₀).target z := by
  let U := (extChartAt I x₀).target
  let chartFunction := coefficientChartCoefficients I α x₀
  have hU : UniqueDiffWithinAt ℝ U z := (isOpen_extChartAt_target x₀).uniqueDiffOn z hz
  have hω : DifferentiableWithinAt ℝ chartFunction U z :=
    (coefficientChartCoefficients_contDiffOn I α x₀).differentiableOn (by simp) z hz
  have hr : chartCoefficients I (complexFormParts I n α).1 x₀ =
      fun y => Complex.reCLM.compContinuousAlternatingMap (chartFunction y) :=
    funext (complexChartCoefficients_realPart I α x₀)
  have hi : chartCoefficients I (complexFormParts I n α).2 x₀ =
      fun y => Complex.imCLM.compContinuousAlternatingMap (chartFunction y) :=
    funext (complexChartCoefficients_imagPart I α x₀)
  have hreal : Complex.reCLM.compContinuousAlternatingMap
      (coefficientChartCoefficients I (complexExteriorDerivative I α) x₀ z) =
      Complex.reCLM.compContinuousAlternatingMap (extDerivWithin chartFunction U z) := by
    calc
      _ = chartCoefficients I (complexFormParts I (n+1) (complexExteriorDerivative I α)).1 x₀ z :=
        (complexChartCoefficients_realPart I (complexExteriorDerivative I α) x₀ z).symm
      _ = chartCoefficients I (exteriorDerivative I (complexFormParts I n α).1) x₀ z :=
        congrArg (fun a : SmoothForm (M := M) I (n+1) => chartCoefficients I a x₀ z)
          (complexExteriorDerivative_realPart I α)
      _ = extDerivWithin (chartCoefficients I (complexFormParts I n α).1 x₀) U z :=
        realChartCoefficients_exteriorDerivative I _ x₀ z hz
      _ = extDerivWithin (fun y => Complex.reCLM.compContinuousAlternatingMap (chartFunction y)) U z := by rw [hr]
      _ = _ := LocalDifferentialForms.extDerivWithin_postcompose Complex.reCLM chartFunction U z hU hω
  have himag : Complex.imCLM.compContinuousAlternatingMap
      (coefficientChartCoefficients I (complexExteriorDerivative I α) x₀ z) =
      Complex.imCLM.compContinuousAlternatingMap (extDerivWithin chartFunction U z) := by
    calc
      _ = chartCoefficients I (complexFormParts I (n+1) (complexExteriorDerivative I α)).2 x₀ z :=
        (complexChartCoefficients_imagPart I (complexExteriorDerivative I α) x₀ z).symm
      _ = chartCoefficients I (exteriorDerivative I (complexFormParts I n α).2) x₀ z :=
        congrArg (fun a : SmoothForm (M := M) I (n+1) => chartCoefficients I a x₀ z)
          (complexExteriorDerivative_imagPart I α)
      _ = extDerivWithin (chartCoefficients I (complexFormParts I n α).2 x₀) U z :=
        realChartCoefficients_exteriorDerivative I _ x₀ z hz
      _ = extDerivWithin (fun y => Complex.imCLM.compContinuousAlternatingMap (chartFunction y)) U z := by rw [hi]
      _ = _ := LocalDifferentialForms.extDerivWithin_postcompose Complex.imCLM chartFunction U z hU hω
  ext v
  apply Complex.ext
  · exact congrArg (fun a => a v) hreal
  · exact congrArg (fun a => a v) himag

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
