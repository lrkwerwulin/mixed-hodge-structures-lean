import CodexAIGCExteriorDerivativeLeibniz
import CodexAIGCComplexAlternatingWedge
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.Alternating.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.ComplexExteriorLeibniz

open ComplexAlternatingWedge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] in
private theorem derivative_restrict {n : ℕ} (a : E → Alt n E) (x : E)
    (ha : DifferentiableAt ℂ a x) :
    extDeriv (fun z => (a z).restrictScalars ℝ) x = (extDeriv a x).restrictScalars ℝ := by
  let T : Alt n E →L[ℝ] FiniteAlternatingWedge.Alt n E :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have hd := T.hasFDerivAt.comp x (ha.hasFDerivAt.restrictScalars ℝ)
  have hf : fderiv ℝ (fun z => (a z).restrictScalars ℝ) x =
      T.comp ((fderiv ℂ a x).restrictScalars ℝ) := hd.fderiv
  ext v
  change extDeriv (fun z => (a z).restrictScalars ℝ) x v = extDeriv a x v
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hf]
  rfl

private theorem wedge_restrict {p q : ℕ} (a : Alt p E) (b : Alt q E) :
    (wedge a b).restrictScalars ℝ =
      FiniteAlternatingWedge.wedge (a.restrictScalars ℝ) (b.restrictScalars ℝ) := by
  ext v
  change wedge a b v = _
  simp only [wedge_apply, FiniteAlternatingWedge.wedge_apply,
    ContinuousAlternatingMap.coe_restrictScalars]

/-- Graded Leibniz for the actual complex alternating wedge, transported from
the real exterior-derivative identity by restriction of scalars. -/
theorem leibniz {p q : ℕ} (a : E → Alt p E) (b : E → Alt q E) (x : E)
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (v : Fin (p + q + 1) → E) :
    extDeriv (fun z => wedge (a z) (b z)) x v =
      wedge (extDeriv a x) (b x) (v ∘ Fin.cast (WedgeBlockIndices.leftDegree p q)) +
        (-1 : ℂ)^p * wedge (a x) (extDeriv b x) v := by
  let A := fun z => (a z).restrictScalars ℝ
  let B := fun z => (b z).restrictScalars ℝ
  let TA : Alt p E →L[ℝ] FiniteAlternatingWedge.Alt p E :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  let TB : Alt q E →L[ℝ] FiniteAlternatingWedge.Alt q E :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have haR : DifferentiableAt ℝ A x := TA.differentiableAt.comp x (ha.restrictScalars ℝ)
  have hbR : DifferentiableAt ℝ B x := TB.differentiableAt.comp x (hb.restrictScalars ℝ)
  have hab : DifferentiableAt ℂ (fun z => wedge (a z) (b z)) x :=
    ((continuousBilinear p q (E := E)).hasFDerivAt_of_bilinear ha.hasFDerivAt
      hb.hasFDerivAt).differentiableAt
  have h := WedgeExteriorDerivative.leibniz A B x haR hbR v
  have he : (fun z => FiniteAlternatingWedge.wedge (A z) (B z)) =
      fun z => (wedge (a z) (b z)).restrictScalars ℝ :=
    funext (fun z => (wedge_restrict (a z) (b z)).symm)
  rw [he, derivative_restrict _ _ hab] at h
  change (extDeriv (fun z => wedge (a z) (b z)) x).restrictScalars ℝ v =
    FiniteAlternatingWedge.wedge (extDeriv (fun z => (a z).restrictScalars ℝ) x)
        ((b x).restrictScalars ℝ) (v ∘ Fin.cast (WedgeBlockIndices.leftDegree p q)) +
      (-1 : ℂ)^p * FiniteAlternatingWedge.wedge ((a x).restrictScalars ℝ)
        (extDeriv (fun z => (b z).restrictScalars ℝ) x) v at h
  rw [derivative_restrict _ _ ha, derivative_restrict _ _ hb, ← wedge_restrict, ← wedge_restrict] at h
  exact h

end CodexAIGC.ComplexExteriorLeibniz

#print axioms CodexAIGC.ComplexExteriorLeibniz.leibniz