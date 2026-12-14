import CodexAIGCCoordinateDeterminantWedge
import CodexAIGCLogCoordinateBasis
import CodexAIGCAlternatingCoordinateAnalytic
import CodexAIGCAnalyticAlternatingPullback
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter ContinuousAlternatingMap
open scoped Topology

namespace CodexAIGC.LogCoordinateTransport
open AlternatingCoordinateExpansion ComplexAlternatingWedge CoordinatePoleIdentity
attribute [local instance] Classical.propDecidable

private def diagonal {d : ℕ} (s : E d) : E d →L[ℂ] E d :=
  ContinuousLinearMap.pi (fun i => s i • ContinuousLinearMap.proj i)

private theorem diagonal_apply {d : ℕ} (s v : E d) (i : Fin d) :
    diagonal s v i = s i * v i := rfl

private def diagonalCLM (d : ℕ) : E d →L[ℂ] (E d →L[ℂ] E d) :=
  LinearMap.toContinuousLinearMap
    { toFun := diagonal
      map_add' := by
        intro a b
        ext v i
        change (a i + b i) * v i = a i * v i + b i * v i
        exact add_mul _ _ _
      map_smul' := by
        intro c a
        ext v i
        change (c * a i) * v i = c * (a i * v i)
        exact mul_assoc _ _ _ }

def weight {d p : ℕ} (S : Finset (Fin d)) (z : E d) (a : Alt p (E d)) : Alt p (E d) :=
  a.compContinuousLinearMap (diagonal (LogCoordinateBasis.scale S z))

theorem weight_apply {d p : ℕ} (S : Finset (Fin d)) (z : E d) (a : Alt p (E d))
    (v : Fin p → E d) :
    weight S z a v = a (fun j i => LogCoordinateBasis.scale S z i * v j i) := rfl

theorem determinant_weight {d p : ℕ} (S : Finset (Fin d)) (z : E d)
    (J : SortedIndex d p) (v : Fin p → E d) :
    weight S z (CoordinateDeterminantWedge.determinant J.val) v =
      LogCoordinateBasis.value S z J v := by
  change CoordinateDeterminantWedge.determinant J.val
    (fun j => diagonal (LogCoordinateBasis.scale S z) (v j)) = _
  rw [CoordinateDeterminantWedge.determinant_apply]
  rfl

theorem wedge_weight {d p q : ℕ} (S : Finset (Fin d)) (z : E d)
    (a : Alt p (E d)) (b : Alt q (E d)) :
    wedge (weight S z a) (weight S z b) = weight S z (wedge a b) := by
  ext v
  change wedge (weight S z a) (weight S z b) v =
    wedge a b (fun i => diagonal (LogCoordinateBasis.scale S z) (v i))
  rw [wedge_apply, wedge_apply]
  rfl

def clear {d p : ℕ} (S : Finset (Fin d)) (A : E d → Alt p (E d)) (z : E d) : Alt p (E d) :=
  ∑ J : SortedIndex d p, (product (LogCoordinateBasis.omitted S J) z *
    A z (fun i => Pi.single (J.val i) 1)) • CoordinateDeterminantWedge.determinant J.val

theorem clear_analytic {d p : ℕ} (S : Finset (Fin d)) {A : E d → Alt p (E d)} {z : E d}
    (ha : AnalyticAt ℂ A z) : AnalyticAt ℂ (clear S A) z := by
  apply Finset.analyticAt_fun_sum
  intro J _
  exact ((product_analytic (LogCoordinateBasis.omitted S J) z).mul
    (AlternatingCoordinateAnalytic.sorted_coefficient_analytic ha J)).smul analyticAt_const

theorem clear_eq {d p : ℕ} (S : Finset (Fin d)) (A : E d → Alt p (E d)) (z : E d)
    (hz : product S z ≠ 0) : clear S A z = product S z • weight S z (A z) := by
  ext v
  change (clear S A z) v =
    product S z * (A z).toAlternatingMap (fun i => diagonal (LogCoordinateBasis.scale S z) (v i))
  rw [sorted_expansion (A z).toAlternatingMap]
  simp only [clear, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [CoordinateDeterminantWedge.determinant_apply]
  change product (LogCoordinateBasis.omitted S J) z * A z (fun i => Pi.single (J.val i) 1) * _ =
    product S z * (A z (fun i => Pi.single (J.val i) 1) * LogCoordinateBasis.value S z J v)
  rw [LogCoordinateBasis.value_factor, ← LogCoordinateBasis.factor_product S z hz J]
  ring

private def unscale {d : ℕ} (S : Finset (Fin d)) (z : E d) : E d →L[ℂ] E d :=
  diagonal (fun i => if i ∈ S then z i else 1)

private theorem scale_inverse {d : ℕ} (S : Finset (Fin d)) (z : E d)
    (hz : product S z ≠ 0) (v : E d) :
    diagonal (LogCoordinateBasis.scale S z) (unscale S z v) = v := by
  funext i
  change LogCoordinateBasis.scale S z i * ((if i ∈ S then z i else 1) * v i) = v i
  by_cases hi : i ∈ S
  · rw [LogCoordinateBasis.scale, if_pos hi, if_pos hi, ← mul_assoc,
      inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mp hz i hi), one_mul]
  · simp only [LogCoordinateBasis.scale, if_neg hi, one_mul]

private theorem unscale_inverse {d : ℕ} (S : Finset (Fin d)) (z : E d)
    (hz : product S z ≠ 0) (v : E d) :
    unscale S z (diagonal (LogCoordinateBasis.scale S z) v) = v := by
  funext i
  change (if i ∈ S then z i else 1) * (LogCoordinateBasis.scale S z i * v i) = v i
  by_cases hi : i ∈ S
  · rw [LogCoordinateBasis.scale, if_pos hi, if_pos hi, ← mul_assoc,
      mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mp hz i hi), one_mul]
  · simp only [LogCoordinateBasis.scale, if_neg hi, one_mul]

private theorem weight_analytic {d p : ℕ} (S : Finset (Fin d)) {A : E d → Alt p (E d)} {z : E d}
    (ha : AnalyticAt ℂ A z) (hz : product S z ≠ 0) :
    AnalyticAt ℂ (fun w => weight S w (A w)) z := by
  apply AnalyticAlternatingPullback.analyticAt p ha
  change AnalyticAt ℂ (fun w => diagonalCLM d (LogCoordinateBasis.scale S w)) z
  apply ((diagonalCLM d).analyticAt _).comp
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i ∈ S
  · have h : AnalyticAt ℂ (fun w : E d => w i) z :=
      (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt z
    simpa only [LogCoordinateBasis.scale, if_pos hi] using! h.inv
      (Finset.prod_ne_zero_iff.mp hz i hi)
  · simpa only [LogCoordinateBasis.scale, if_neg hi] using
      (analyticAt_const (v := (1 : ℂ)) (x := z))

private def expAlong {d : ℕ} (S : Finset (Fin d)) (w : E d) : E d :=
  fun i => if i ∈ S then Complex.exp (w i) else w i

private theorem expAlong_analytic {d : ℕ} (S : Finset (Fin d)) (w : E d) :
    AnalyticAt ℂ (expAlong S) w := by
  apply analyticAt_pi_iff.mpr
  intro i
  have h : AnalyticAt ℂ (fun u : E d => u i) w :=
    (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt w
  by_cases hi : i ∈ S
  · simpa only [expAlong, if_pos hi] using! analyticAt_cexp.comp h
  · simpa only [expAlong, if_neg hi] using h

private theorem expAlong_derivative {d : ℕ} (S : Finset (Fin d)) (w : E d) :
    fderiv ℂ (expAlong S) w = unscale S (expAlong S w) := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi''
  intro i
  let L : E d →L[ℂ] ℂ := ContinuousLinearMap.proj i
  by_cases hi : i ∈ S
  · have he : L.comp (unscale S (expAlong S w)) =
        Complex.exp (w i) • L := by
      ext v
      simp only [L, unscale, expAlong, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, diagonal_apply, if_pos hi,
        _root_.smul_apply, smul_eq_mul]
    rw [show ContinuousLinearMap.proj i = L from rfl, he]
    simpa only [expAlong, if_pos hi, Function.comp_apply, L, ContinuousLinearMap.proj_apply] using!
      (Complex.hasDerivAt_exp (w i)).comp_hasFDerivAt w L.hasFDerivAt
  · have he : L.comp (unscale S (expAlong S w)) = L := by
      ext v
      simp only [L, unscale, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, diagonal_apply, if_neg hi, one_mul]
    rw [show ContinuousLinearMap.proj i = L from rfl, he]
    simpa only [expAlong, if_neg hi, L, ContinuousLinearMap.proj_apply] using! L.hasFDerivAt

def weightedDerivative {d p : ℕ} (S : Finset (Fin d)) (A : E d → Alt p (E d))
    (z : E d) : Alt (p+1) (E d) :=
  alternatizeUncurryFin ((fderiv ℂ A z).comp (unscale S z))

theorem derivative_weight {d p : ℕ} (S : Finset (Fin d)) {A : E d → Alt p (E d)} {z : E d}
    (ha : AnalyticAt ℂ A z) (hz : product S z ≠ 0) :
    extDeriv (fun w => weight S w (A w)) z = weight S z (weightedDerivative S A z) := by
  let u : E d := fun i => if i ∈ S then Complex.log (z i) else z i
  have hu : expAlong S u = z := by
    funext i
    by_cases hi : i ∈ S
    · simp only [expAlong, u, if_pos hi, Complex.exp_log (Finset.prod_ne_zero_iff.mp hz i hi)]
    · simp only [expAlong, u, if_neg hi]
  let F := expAlong S
  let B := fun w => weight S w (A w)
  have hB : DifferentiableAt ℂ B (F u) := by
    change DifferentiableAt ℂ _ (expAlong S u)
    rw [hu]
    exact (weight_analytic S ha hz).differentiableAt
  have hfun : (fun w => (B (F w)).compContinuousLinearMap (fderiv ℂ F w)) = A ∘ F := by
    funext w
    have hF : product S (F w) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      change (if i ∈ S then Complex.exp (w i) else w i) ≠ 0
      rw [if_pos hi]
      exact Complex.exp_ne_zero _
    ext v
    change A (F w) (fun i => diagonal (LogCoordinateBasis.scale S (F w))
      (fderiv ℂ F w (v i))) = A (F w) v
    rw [expAlong_derivative S w]
    congr 1
    funext i
    exact scale_inverse S (F w) hF (v i)
  have h := extDeriv_pullback hB ((expAlong_analytic S u).contDiffAt (n := ⊤)) le_top
  rw [hfun, expAlong_derivative S u, show F u = z from hu, hu] at h
  have hder : fderiv ℂ (A ∘ F) u = (fderiv ℂ A z).comp (unscale S z) := by
    have hA : DifferentiableAt ℂ A (F u) := by change DifferentiableAt ℂ A (expAlong S u); rw [hu]; exact ha.differentiableAt
    rw [fderiv_comp u hA (expAlong_analytic S u).differentiableAt, expAlong_derivative S u,
      show F u = z from hu, hu]
  change alternatizeUncurryFin (fderiv ℂ (A ∘ F) u) = _ at h
  rw [hder] at h
  ext v
  have he := congrArg (fun a : Alt (p+1) (E d) =>
    a (fun i => diagonal (LogCoordinateBasis.scale S z) (v i))) h
  change weight S z (weightedDerivative S A z) v = extDeriv B z
    (fun i => unscale S z (diagonal (LogCoordinateBasis.scale S z) (v i))) at he
  rw [show (fun i => unscale S z (diagonal (LogCoordinateBasis.scale S z) (v i))) = v
    from funext (fun i => unscale_inverse S z hz (v i))] at he
  exact he.symm

theorem weightedDerivative_analytic {d p : ℕ} (S : Finset (Fin d))
    {A : E d → Alt p (E d)} {z : E d} (ha : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (weightedDerivative S A) z := by
  have hu : AnalyticAt ℂ (unscale S) z := by
    change AnalyticAt ℂ (fun w => diagonalCLM d (fun i => if i ∈ S then w i else 1)) z
    apply ((diagonalCLM d).analyticAt _).comp
    apply analyticAt_pi_iff.mpr
    intro i
    by_cases hi : i ∈ S
    · have h : AnalyticAt ℂ (fun w : E d => w i) z :=
        (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt z
      simpa only [if_pos hi] using h
    · simpa only [if_neg hi] using (analyticAt_const (v := (1 : ℂ)) (x := z))
  let c := ContinuousLinearMap.compL ℂ (E d) (E d) (Alt p (E d))
  have hc := (ContinuousLinearMap.analyticAt_bilinear (E := E d →L[ℂ] Alt p (E d))
    (F := E d →L[ℂ] E d) (G := E d →L[ℂ] Alt p (E d)) c
    (fderiv ℂ A z, unscale S z)).comp₂ ha.fderiv hu
  exact ((alternatizeUncurryFinCLM ℂ (E d) ℂ).analyticAt _).comp hc

end CodexAIGC.LogCoordinateTransport

#print axioms CodexAIGC.LogCoordinateTransport.clear_eq
#print axioms CodexAIGC.LogCoordinateTransport.derivative_weight
