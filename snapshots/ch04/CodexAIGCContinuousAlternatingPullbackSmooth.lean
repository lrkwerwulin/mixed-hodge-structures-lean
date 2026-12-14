import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff

namespace CodexAIGC.ContinuousAlternatingPullbackSmooth

private abbrev V (m : ℕ) := Fin m → ℝ

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m p : ℕ}

/-- Continuously varying alternating forms can be evaluated after a
continuously varying linear map in the same differentiability class. -/
theorem contDiff {s : WithTop ℕ∞}
    {a : P → E [⋀^Fin p]→L[ℝ] ℂ} {L : P → V m →L[ℝ] E}
    (ha : ContDiff ℝ s a) (hL : ContDiff ℝ s L) :
    ContDiff ℝ s (fun x => (a x).compContinuousLinearMap (L x)) := by
  classical
  let M := ContinuousMultilinearMap ℝ (fun _ : Fin p => V m) ℂ
  let b := Pi.basisFun ℝ (Fin m)
  let eval : M →ₗ[ℝ] ((Fin p → Fin m) → ℂ) :=
    { toFun := fun f J => f (fun i => b (J i))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hEval : Function.Injective eval := by
    intro f g he
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => b)
    intro J
    exact congrFun he J
  letI : FiniteDimensional ℝ M := FiniteDimensional.of_injective eval hEval
  let J : (V m [⋀^Fin p]→L[ℝ] ℂ) →ₗ[ℝ] M :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLinear
  obtain ⟨pr,hpr⟩ := J.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ContinuousAlternatingMap.toContinuousMultilinearMap_injective)
  let Q : M →L[ℝ] (V m [⋀^Fin p]→L[ℝ] ℂ) := LinearMap.toContinuousLinearMap pr
  let Z := (Fin p → (V m →L[ℝ] E)) × ContinuousMultilinearMap ℝ (fun _ : Fin p => E) ℂ
  let composition (v : Z) : M := v.2.compContinuousLinearMap v.1
  have hComposition : ContDiff ℝ s composition :=
    (show AnalyticOnNhd ℝ composition univ from
      ContinuousMultilinearMap.analyticOnNhd_uncurry_compContinuousLinearMap).contDiff
  let C : (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin p => E) ℂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hL' : ContDiff ℝ s (fun x => fun _ : Fin p => L x) :=
    contDiff_pi.mpr (fun _ => hL)
  have hComp : ContDiff ℝ s (fun x => Q (composition ((fun _ => L x), C (a x)))) :=
    Q.contDiff.comp (hComposition.comp (hL'.prodMk (C.contDiff.comp ha)))
  have he : (fun x => Q (composition ((fun _ => L x), C (a x)))) =
      fun x => (a x).compContinuousLinearMap (L x) := by
    funext x
    change pr (J ((a x).compContinuousLinearMap (L x))) = _
    exact LinearMap.congr_fun hpr _
  rwa [he] at hComp

#print axioms contDiff

end CodexAIGC.ContinuousAlternatingPullbackSmooth