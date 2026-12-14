import CodexAIGCAlternatingCoordinateExpansion
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.AlternatingCoordinateAnalytic
open AlternatingCoordinateExpansion

def evaluation {d p : ℕ} (v : Fin p → E d) :
    ((E d) [⋀^Fin p]→L[ℂ] ℂ) →L[ℂ] ℂ :=
  (ContinuousMultilinearMap.apply ℂ (fun _ : Fin p => E d) ℂ v).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℂ)

theorem evaluation_apply {d p : ℕ} (v : Fin p → E d)
    (a : (E d) [⋀^Fin p]→L[ℂ] ℂ) : evaluation v a = a v := rfl

theorem coefficient_analytic {d p : ℕ} {a : E d → (E d) [⋀^Fin p]→L[ℂ] ℂ}
    {z : E d} (ha : AnalyticAt ℂ a z) (s : Index d p) :
    AnalyticAt ℂ (fun w => coefficient (a w).toAlternatingMap s) z := by
  let v : Fin p → E d := fun i => Pi.single (enumerate s i) 1
  change AnalyticAt ℂ ((evaluation v) ∘ a) z
  exact ((evaluation v).analyticAt (a z)).comp ha

theorem sorted_coefficient_analytic {d p : ℕ}
    {a : E d → (E d) [⋀^Fin p]→L[ℂ] ℂ} {z : E d}
    (ha : AnalyticAt ℂ a z) (J : SortedIndex d p) :
    AnalyticAt ℂ (fun w => a w (fun i => Pi.single (J.val i) 1)) z := by
  let v : Fin p → E d := fun i => Pi.single (J.val i) 1
  change AnalyticAt ℂ ((evaluation v) ∘ a) z
  exact ((evaluation v).analyticAt (a z)).comp ha

theorem coefficient_derivative {d p : ℕ}
    {a : E d → (E d) [⋀^Fin p]→L[ℂ] ℂ} {z : E d}
    (ha : DifferentiableAt ℂ a z) (s : Index d p) (v : E d) :
    fderiv ℂ (fun w => coefficient (a w).toAlternatingMap s) z v =
      coefficient (fderiv ℂ a z v).toAlternatingMap s := by
  exact fderiv_continuousAlternatingMap_apply_const_apply ha
    (fun i => Pi.single (enumerate s i) 1) v

end CodexAIGC.AlternatingCoordinateAnalytic
