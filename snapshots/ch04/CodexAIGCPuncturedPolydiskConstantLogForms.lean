import CodexAIGCPuncturedPolydiskCoverDerivative
import CodexAIGCAlternatingCoordinateExpansion
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff

namespace CodexAIGC.PuncturedPolydiskConstantLogForms

open CoordinateDivisionCoefficients (E)
open PuncturedPolydiskAxisFill PuncturedPolydiskExponential PuncturedPolydiskCoverDerivative

variable {d p : ℕ} (K : Finset (Fin (d+1)))

private abbrev Form := E (d+1) [⋀^Fin p]→L[ℂ] ℂ

def form (a : Form (d := d) (p := p)) (z : E (d+1)) : Form (d := d) (p := p) :=
  a.compContinuousLinearMap (logarithmicTangent K z)

private theorem analyticAt_of_basis_values {a : E (d+1) → Form (d := d) (p := p)} {z : E (d+1)}
    (h : ∀ J : Fin p → Fin (d+1),
      AnalyticAt ℂ (fun w => a w (fun i => Pi.single (J i) 1)) z) :
    AnalyticAt ℂ a z := by
  let ev : Form (d := d) (p := p) →ₗ[ℂ] ((Fin p → Fin (d+1)) → ℂ) :=
    { toFun := fun b J => b (fun i => Pi.single (J i) 1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Injective ev := by
    intro b c hbc
    ext v
    change b.toAlternatingMap v = c.toAlternatingMap v
    rw [AlternatingCoordinateExpansion.sorted_expansion,
      AlternatingCoordinateExpansion.sorted_expansion]
    apply Finset.sum_congr rfl
    intro J _
    exact congrArg (· * Matrix.det (fun i j : Fin p => v j (J.val i))) (congrFun hbc J.val)
  obtain ⟨m,hm⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let L := m.toContinuousLinearMap
  have hEv : AnalyticAt ℂ (fun w => ev (a w)) z := AnalyticAt.pi h
  have hComp : AnalyticAt ℂ (fun w => L (ev (a w))) z :=
    (L.analyticAt (ev (a z))).comp (f := fun w => ev (a w)) hEv
  have hEq : (fun w => L (ev (a w))) = a := funext (fun w => LinearMap.congr_fun hm (a w))
  rwa [hEq] at hComp

theorem analytic {A : Fin (d+1) → Set ℂ} {r : ℝ} (a : Form (d := d) (p := p)) :
    AnalyticOnNhd ℂ (form K a) (domain A r K) := by
  intro z hz
  apply analyticAt_of_basis_values
  intro J
  let v (w : E (d+1)) (i : Fin p) := logarithmicTangent K w (Pi.single (J i) 1)
  have hv : AnalyticAt ℂ v z := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    let k := (Pi.single (J i) (1 : ℂ) : Fin (d+1) → ℂ) j
    have hK : AnalyticAt ℂ (fun _ : E (d+1) => k) z := analyticAt_const
    by_cases hj : j ∈ K
    · have hEval : AnalyticAt ℂ (fun w : E (d+1) => w j) z :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d+1) => ℂ) j).analyticAt z
      have hInv : AnalyticAt ℂ (fun w : E (d+1) => (w j)⁻¹) z := hEval.inv (nonzero A r K hz hj)
      simpa only [v,logarithmicTangent,diagonal_apply,if_pos hj,k] using hK.fun_mul hInv
    · simpa only [v,logarithmicTangent,diagonal_apply,if_neg hj,mul_one,k] using hK
  exact (a.toContinuousMultilinearMap.analyticAt (x := v z)).comp hv

private theorem cover_analyticAt (w : E (d+1)) : AnalyticAt ℂ (cover K) w := by
  apply AnalyticAt.pi
  intro i
  have he : AnalyticAt ℂ (fun u : E (d+1) => u i) w :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d+1) => ℂ) i).analyticAt w
  by_cases hi : i ∈ K
  · simp only [cover,if_pos hi]
    exact he.cexp
  · simpa only [cover,if_neg hi] using he

theorem closed {A : Fin (d+1) → Set ℂ} {r : ℝ} (a : Form (d := d) (p := p)) :
    EqOn (extDeriv (form K a)) 0 (domain A r K) := by
  intro z hz
  let w := lift K z
  have hw : cover K w = z := cover_lift K hz
  have hPull : (fun u => (form K a (cover K u)).compContinuousLinearMap
      (fderiv ℂ (cover K) u)) = (fun _ => a) := by
    funext u
    change (form K a (cover K u)).compContinuousLinearMap (fderiv ℂ (cover K) u) = a
    rw [(hasFDerivAt_cover K u).fderiv]
    ext v
    exact congrArg a (funext (fun i => logarithmic_right_inverse K u (v i)))
  have hDeriv := extDeriv_pullback (f := cover K) (x := w)
    (show DifferentiableAt ℂ (form K a) (cover K w) by
      rw [hw]
      exact (analytic K a z hz).differentiableAt)
    ((cover_analyticAt K w).contDiffAt (n := 2)) (by simp)
  rw [hPull, extDeriv, fderiv_fun_const, Pi.zero_apply, (hasFDerivAt_cover K w).fderiv, hw] at hDeriv
  have hLeft (v : E (d+1)) : differential K w (logarithmicTangent K z v) = v := by
    rw [← hw]
    funext i
    by_cases hi : i ∈ K
    · simp only [logarithmicTangent,differential,diagonal_apply,cover,if_pos hi]
      rw [mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
    · simp only [logarithmicTangent,differential,diagonal_apply,if_neg hi,mul_one]
  ext v
  have hEval := congrArg (fun b => b (fun i => logarithmicTangent K z (v i))) hDeriv
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,hLeft,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply] using hEval.symm

#print axioms analytic
#print axioms closed

end CodexAIGC.PuncturedPolydiskConstantLogForms
