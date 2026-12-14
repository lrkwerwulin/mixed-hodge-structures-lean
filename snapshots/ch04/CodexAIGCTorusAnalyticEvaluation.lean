import CodexAIGCTorusAnalyticAtlas
import CodexAIGCTorusLaurentCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false

open Filter MvPolynomial Topology
open scoped Topology
open CodexAIGC.TorusAnalyticAtlas CodexAIGC.TorusLaurentCoordinates

namespace CodexAIGC.TorusAnalyticEvaluation

private theorem coordinate_ne_zero (x : Torus) (i : Fin 2) : x.val i ≠ 0 := by
  have hx : x.val 0 ≠ 0 ∧ x.val 1 ≠ 0 := x.property
  fin_cases i
  · exact hx.1
  · exact hx.2

def units (x : Torus) (i : Fin 2) : ℂˣ := Units.mk0 (x.val i) (coordinate_ne_zero x i)

def evaluation (x : Torus) : LocalizedRing →ₐ[ℂ] ℂ := localizedEvaluation (units x)

@[simp]
theorem evaluation_X (x : Torus) (i : Fin 2) :
    evaluation x (algebraMap PolynomialRing LocalizedRing (X i)) = x.val i :=
  localizedEvaluation_X (units x) i

private theorem valuation_polynomial (x : Torus) (p : PolynomialRing) :
    evaluation x (algebraMap PolynomialRing LocalizedRing p) = aeval x.val p := by
  rw [evaluation, localizedEvaluation, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

private theorem denominator_ne_zero (x : Torus) : aeval x.val denominator ≠ 0 := by
  simpa only [denominator, map_mul, aeval_X] using
    mul_ne_zero (coordinate_ne_zero x 0) (coordinate_ne_zero x 1)

private theorem exists_fraction_evaluation (b : LocalizedRing) :
    ∃ (n : ℕ) (p : PolynomialRing), ∀ x : Torus,
      evaluation x b = aeval x.val p / (aeval x.val denominator) ^ n := by
  obtain ⟨n, p, h⟩ := IsLocalization.Away.surj denominator b
  refine ⟨n, p, fun x => (eq_div_iff (pow_ne_zero n (denominator_ne_zero x))).2 ?_⟩
  simpa only [map_mul, map_pow, valuation_polynomial] using congrArg (evaluation x) h

private theorem analyticAt_aeval {f : Coordinates → Coordinates} {z : Coordinates}
    (h : AnalyticAt ℂ f z) (p : PolynomialRing) :
    AnalyticAt ℂ (fun w => aeval (f w) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : Coordinates => a) z)
  | add p q hp hq =>
    exact (hp.add hq).congr (Eventually.of_forall fun w => (map_add (aeval (f w)) p q).symm)
  | mul_X p i hp =>
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i
    have hi : AnalyticAt ℂ (fun w => f w i) z := (proj.analyticAt _).comp h
    apply (hp.mul hi).congr
    exact Eventually.of_forall (fun w => by
      change aeval (f w) p * f w i = aeval (f w) (p * X i)
      rw [map_mul, aeval_X])

/-- Localized polynomial functions are holomorphic in the original
coordinates and after any analytic change of coordinates into the torus. -/
theorem analyticAt_evaluation {f : Coordinates → Torus} {z : Coordinates}
    (h : AnalyticAt ℂ (fun w => (f w).val) z) (b : LocalizedRing) :
    AnalyticAt ℂ (fun w => evaluation (f w) b) z := by
  obtain ⟨n, p, he⟩ := exists_fraction_evaluation b
  have hp := analyticAt_aeval h p
  have hd := analyticAt_aeval h denominator
  exact (hp.div (hd.pow n) (pow_ne_zero n (denominator_ne_zero (f z)))).congr
    (Eventually.of_forall fun w => (he (f w)).symm)

theorem continuous_evaluation (b : LocalizedRing) :
    Continuous (fun x : Torus => evaluation x b) := by
  obtain ⟨n, p, he⟩ := exists_fraction_evaluation b
  have hA (q : PolynomialRing) :
      Continuous (fun w : Coordinates => aeval w q) :=
    continuous_iff_continuousAt.mpr (fun z => (analyticAt_aeval analyticAt_id q).continuousAt)
  have hp : Continuous fun x : Torus => aeval x.val p := (hA p).comp continuous_subtype_val
  have hd : Continuous fun x : Torus => aeval x.val denominator :=
    (hA denominator).comp continuous_subtype_val
  rw [funext he]
  exact hp.div (hd.pow n) (fun x => pow_ne_zero n (denominator_ne_zero x))

/-- Complex points of the localized polynomial ring are exactly the pairs
of nonzero complex coordinates. -/
def evaluationEquiv : Torus ≃ (LocalizedRing →ₐ[ℂ] ℂ) where
  toFun := evaluation
  invFun e := ⟨fun i => e (algebraMap PolynomialRing LocalizedRing (X i)), by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := LocalizedRing) denominator).map e
    have he : e (algebraMap PolynomialRing LocalizedRing (X 0)) *
        e (algebraMap PolynomialRing LocalizedRing (X 1)) ≠ 0 := by
      simpa only [denominator, map_mul] using h.ne_zero
    exact ⟨left_ne_zero_of_mul he, right_ne_zero_of_mul he⟩⟩
  left_inv x := Subtype.ext (funext (evaluation_X x))
  right_inv e := localized_ext (fun i => evaluation_X _ i)

#print axioms analyticAt_evaluation
#print axioms continuous_evaluation
#print axioms evaluationEquiv

end CodexAIGC.TorusAnalyticEvaluation
