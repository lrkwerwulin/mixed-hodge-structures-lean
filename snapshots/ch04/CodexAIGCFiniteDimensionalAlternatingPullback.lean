import CodexAIGCContinuousAlternatingPullbackSmooth
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
set_option autoImplicit false

open scoped ContDiff

namespace CodexAIGC.FiniteDimensionalAlternatingPullback

variable {B E V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℕ} {s : WithTop ℕ∞}

/-- The smoothness rule for simultaneous variation of a form and its
tangent map holds in arbitrary finite-dimensional real coordinates. -/
theorem contDiffOn {U : Set B}
    {a : B → E [⋀^Fin p]→L[ℝ] ℂ} {L : B → V →L[ℝ] E}
    (ha : ContDiffOn ℝ s a U) (hL : ContDiffOn ℝ s L U) :
    ContDiffOn ℝ s (fun x => (a x).compContinuousLinearMap (L x)) U := by
  let N := Fin (Module.finrank ℝ V) → ℝ
  let e : V ≃L[ℝ] N := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let K : (V →L[ℝ] E) →L[ℝ] (N →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ N V E).flip e.symm.toContinuousLinearMap
  let R : (N [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM e.toContinuousLinearMap
  let Q := (E [⋀^Fin p]→L[ℝ] ℂ) × (V →L[ℝ] E)
  let v (q : Q) := q.1.compContinuousLinearMap (K q.2)
  have hFirst : ContDiff ℝ s (fun q : Q => q.1) := contDiff_fst
  have hSecond : ContDiff ℝ s (fun q : Q => K q.2) := K.contDiff.comp contDiff_snd
  have hV : ContDiff ℝ s v := ContinuousAlternatingPullbackSmooth.contDiff hFirst hSecond
  have hEq : (fun x => (a x).compContinuousLinearMap (L x)) =
      (fun x => R (v (a x, L x))) := by
    funext x
    ext w
    change a x (fun i => L x (w i)) = a x (fun i => L x (e.symm (e (w i))))
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [hEq]
  exact (R.contDiff.comp hV).comp_contDiffOn (ha.prodMk hL)

#print axioms contDiffOn

end CodexAIGC.FiniteDimensionalAlternatingPullback
