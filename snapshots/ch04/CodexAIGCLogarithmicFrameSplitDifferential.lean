import CodexAIGCLogarithmicCoordinateConeFormula
import CodexAIGCLogarithmicFrameSplit
import CodexAIGCPuncturedDiscDifferentialSections
import Mathlib.Analysis.Calculus.FDeriv.Congr

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped BigOperators Topology

namespace CodexAIGC.LogarithmicFrameSplitDifferential

open CoordinateDivisionCoefficients (E normal)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula RegularEulerPrimitive
  PuncturedDiscDescent PuncturedDiscEulerSplit PuncturedDiscEulerOperator AnalyticDirectionalDerivative

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))}
  (i : Fin (d+1)) (K : Finset (Fin (d+1)))
  (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r) (hP : IsOpen P)

theorem exterior_analytic {q : ℕ} {a : E (d+1) → Form (d+1) q}
    (ha : AnalyticOnNhd ℂ a U) : AnalyticOnNhd ℂ (extDeriv a) U := by
  intro z hz
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (E (d+1)) ℂ).analyticAt
    (fderiv ℂ a z)).comp (ha z hz).fderiv

include hDom in
private theorem mem_of_split_symm {x : E d × ℂ} (hx : x ∈ P ×ˢ puncturedDisc r) :
    (split i).symm x ∈ U := (hDom _).2 (by rwa [(split i).apply_symm_apply])

include hDom hP in
/-- The actual frame coefficient viewed as a section on the split domain. -/
def splitCoefficient {q : ℕ} (a : E (d+1) → Form (d+1) q)
    (ha : AnalyticOnNhd ℂ a U) (J : Fin q → Fin (d+1)) :
    functions (P ×ˢ puncturedDisc r) :=
  holomorphicSection (punctured_product_open hP r)
    (coefficient K a J ∘ (split i).symm) (fun x hx =>
      (coefficient_analytic K (ha _ (mem_of_split_symm i hDom hx)) J).comp
        (f := (split i).symm) ((split i).symm.toContinuousLinearMap.analyticAt x))

theorem splitCoefficient_value {q : ℕ} (a : E (d+1) → Form (d+1) q)
    (ha : AnalyticOnNhd ℂ a U) (J : Fin q → Fin (d+1))
    {x : E d × ℂ} (hx : x ∈ P ×ˢ puncturedDisc r) :
    (splitCoefficient i K hDom hP a ha J).val x =
      coefficient K a J ((split i).symm x) :=
  holomorphicSection_value _ _ _ hx

def weight (j : Fin d) (x : E d) : ℂ :=
  if i.succAbove j ∈ K then x j else 1

theorem weight_analytic (j : Fin d) : AnalyticOnNhd ℂ (weight i K j) P := by
  intro x _
  by_cases h : i.succAbove j ∈ K
  · have he : weight i K j = fun y : E d => y j := funext (fun _ => if_pos h)
    rw [he]
    exact (ContinuousLinearMap.proj j : E d →L[ℂ] ℂ).analyticAt x
  · have he : weight i K j = fun _ : E d => 1 := funext (fun _ => if_neg h)
    rw [he]
    exact analyticAt_const

private theorem coefficient_derivative {q : ℕ} (a : E (d+1) → Form (d+1) q)
    (ha : AnalyticOnNhd ℂ a U) (J : Fin q → Fin (d+1))
    {x : E d × ℂ} (hx : x ∈ P ×ˢ puncturedDisc r) :
    fderiv ℂ (splitCoefficient i K hDom hP a ha J).val x =
      fderiv ℂ (coefficient K a J ∘ (split i).symm) x := by
  have he : (splitCoefficient i K hDom hP a ha J).val =ᶠ[𝓝 x]
      (coefficient K a J ∘ (split i).symm) :=
    ((punctured_product_open hP r).eventually_mem hx).mono
      (fun _ hy => splitCoefficient_value i K hDom hP a ha J hy)
  exact he.fderiv_eq

private theorem normal_value {q : ℕ} (hi : i ∈ K) (a : E (d+1) → Form (d+1) q)
    (ha : AnalyticOnNhd ℂ a U) (J : Fin q → Fin (d+1))
    {x : E d × ℂ} (hx : x ∈ P ×ˢ puncturedDisc r) :
    (normalDerivativeSection hP (splitCoefficient i K hDom hP a ha J)).val x =
      fderiv ℂ (coefficient K a J) ((split i).symm x) (frame K i ((split i).symm x)) := by
  rw [← normalDerivativeSection_agrees hP _ hx]
  unfold euler applyAt
  rw [coefficient_derivative i K hDom hP a ha J hx]
  let z := (split i).symm x
  have h := LogarithmicFrameSplit.derivative_normal i K hi
    (coefficient_analytic K (ha z (mem_of_split_symm i hDom hx)) J).differentiableAt
  simpa only [z, (split i).apply_symm_apply, euler, applyAt] using h

private theorem tangent_value {q : ℕ} (a : E (d+1) → Form (d+1) q)
    (ha : AnalyticOnNhd ℂ a U) (J : Fin q → Fin (d+1)) (j : Fin d)
    {x : E d × ℂ} (hx : x ∈ P ×ˢ puncturedDisc r) :
    (tangentialDerivativeSection hP (splitCoefficient i K hDom hP a ha J)
        (normal j) (weight_analytic i K (P := P) j)).val x =
      fderiv ℂ (coefficient K a J) ((split i).symm x)
        (frame K (i.succAbove j) ((split i).symm x)) := by
  rw [← tangentialDerivativeSection_agrees hP _ _ _ hx]
  change weight i K j x.1 * applyAt (splitCoefficient i K hDom hP a ha J).val (normal j,0) x = _
  unfold applyAt
  rw [coefficient_derivative i K hDom hP a ha J hx]
  let z := (split i).symm x
  have h := LogarithmicFrameSplit.derivative_tangent i K
    (coefficient_analytic K (ha z (mem_of_split_symm i hDom hx)) J).differentiableAt j
  simpa only [z, (split i).apply_symm_apply, applyAt, weight, normal] using h

set_option maxHeartbeats 1000000 in
/-- The normal-first differential is the Euler derivative minus the
signed tangential derivatives as an equality of actual holomorphic sections. -/
theorem exterior_normal_section (hi : i ∈ K)
    (a : E (d+1) → Form (d+1) (p+1)) (ha : AnalyticOnNhd ℂ a U) (L : Fin (p+1) → Fin d) :
    let J := i.succAbove ∘ L
    splitCoefficient i K hDom hP (extDeriv a) (exterior_analytic ha) (Fin.cons i J) =
      normalDerivativeSection hP (splitCoefficient i K hDom hP a ha J) -
        ∑ j : Fin (p+1), (((-1 : ℤ)^j.val : ℤ) : ℂ) •
          tangentialDerivativeSection hP
            (splitCoefficient i K hDom hP a ha (Fin.cons i (j.removeNth J)))
            (normal (L j)) (weight_analytic i K (P := P) (L j)) := by
  dsimp only
  apply sections_ext
  intro x hx
  simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul, Pi.smul_apply, splitCoefficient_value i K hDom hP _ _ _ hx,
    normal_value i K hDom hP hi _ _ _ hx, tangent_value i K hDom hP _ _ _ _ hx]
  simpa only [Function.comp_apply, Int.cast_smul_eq_zsmul] using
    exterior_cons K (ha _ (mem_of_split_symm i hDom hx)).differentiableAt i (i.succAbove ∘ L)

set_option maxHeartbeats 1000000 in
theorem exterior_tangent_section (a : E (d+1) → Form (d+1) p)
    (ha : AnalyticOnNhd ℂ a U) (L : Fin (p+1) → Fin d) :
    let J := i.succAbove ∘ L
    splitCoefficient i K hDom hP (extDeriv a) (exterior_analytic ha) J =
      ∑ j : Fin (p+1), (((-1 : ℤ)^j.val : ℤ) : ℂ) •
        tangentialDerivativeSection hP (splitCoefficient i K hDom hP a ha (j.removeNth J))
          (normal (L j)) (weight_analytic i K (P := P) (L j)) := by
  dsimp only
  apply sections_ext
  intro x hx
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    splitCoefficient_value i K hDom hP _ _ _ hx, tangent_value i K hDom hP _ _ _ _ hx]
  have h := exterior_coefficient (d := d+1) (p := p) K (ω := a)
    (ha _ (mem_of_split_symm i hDom hx)).differentiableAt (i.succAbove ∘ L)
  change coefficient K (extDeriv a) (i.succAbove ∘ L) ((split i).symm x) =
    ∑ j : Fin (p+1), ((-1 : ℤ)^j.val) •
      fderiv ℂ (coefficient K a (j.removeNth (i.succAbove ∘ L))) ((split i).symm x)
        (frame K (i.succAbove (L j)) ((split i).symm x)) at h
  simpa only [Int.cast_smul_eq_zsmul] using h

#print axioms exterior_normal_section
#print axioms exterior_tangent_section

end CodexAIGC.LogarithmicFrameSplitDifferential
