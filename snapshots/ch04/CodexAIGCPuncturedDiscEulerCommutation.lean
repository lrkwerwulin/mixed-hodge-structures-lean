import CodexAIGCPuncturedDiscEulerOperator
import CodexAIGCPuncturedDiscEulerTangent
import Mathlib.Analysis.Calculus.FDeriv.Congr

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

namespace CodexAIGC.PuncturedDiscEulerOperator

open PuncturedDiscDescent PuncturedDiscEulerSplit AnalyticDirectionalDerivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ℝ} {P : Set E} {z₀ : ℂ}

private theorem derivative_eqOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set F} {f g : F → ℂ} (hU : IsOpen U) (he : EqOn f g U) (v : F) :
    EqOn (applyAt f v) (applyAt g v) U := by
  intro x hx
  have hnear : f =ᶠ[𝓝 x] g := (hU.eventually_mem hx).mono (fun _ hy => he hy)
  exact congrArg (fun L : F →L[ℂ] ℂ => L v) hnear.fderiv_eq

private theorem puncturedOpen : IsOpen (puncturedDisc r) := by
  change IsOpen ({0}ᶜ ∩ {z : ℂ | ‖z‖ < r})
  exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)

/-- The primitive of an Euler derivative is the original coefficient
with its base section subtracted, and its constant Euler term vanishes. -/
theorem split_euler (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f g : functions (P ×ˢ puncturedDisc r))
    (h : EqOn (euler f.val) g.val (P ×ˢ puncturedDisc r)) :
    EqOn (split hP hr hz₀ g).1.val (fun _ => 0) P ∧
      EqOn (split hP hr hz₀ g).2.val (fun x => f.val x - f.val (x.1,z₀))
        (P ×ˢ puncturedDisc r) :=
  split_values hP hr hz₀ g ((Data.ofEuler f.property.1 hz₀).congr h)

/-- The signed tangential differential can pass through the normal Euler
split, including the logarithmic scalar weight of its direction. -/
theorem split_tangent (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f g : functions (P ×ˢ puncturedDisc r)) (v : E) {c : E → ℂ}
    (hc : AnalyticOnNhd ℂ c P)
    (h : EqOn (fun x => c x.1 * applyAt f.val (v,0) x) g.val (P ×ˢ puncturedDisc r)) :
    EqOn (split hP hr hz₀ g).1.val (fun p => c p * applyAt (split hP hr hz₀ f).1.val v p) P ∧
      EqOn (split hP hr hz₀ g).2.val
        (fun x => c x.1 * applyAt (split hP hr hz₀ f).2.val (v,0) x) (P ×ˢ puncturedDisc r) := by
  obtain ⟨S⟩ := Data.nonempty hr hP f.property.1 hz₀
  have hs := split_values hP hr hz₀ f S
  have ht := split_values hP hr hz₀ g ((S.tangent hP f.property.1 hz₀ v hc).congr h)
  refine ⟨?_,?_⟩
  · intro p hp
    change (split hP hr hz₀ g).1.val p = c p * applyAt (split hP hr hz₀ f).1.val v p
    have hd := derivative_eqOn hP hs.1 v hp
    exact (ht.1 hp).trans (congrArg (fun t => c p * t) hd.symm)
  · intro x hx
    change (split hP hr hz₀ g).2.val x = c x.1 * applyAt (split hP hr hz₀ f).2.val (v,0) x
    have hd := derivative_eqOn (hP.prod puncturedOpen) hs.2 (v,0) hx
    exact (ht.2 hx).trans (congrArg (fun t => c x.1 * t) hd.symm)

/-- Applying the Euler derivative to the primitive removes precisely
the constant Euler term. -/
theorem euler_split (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions (P ×ˢ puncturedDisc r)) :
    EqOn (euler (split hP hr hz₀ f).2.val)
      (fun x => f.val x - (split hP hr hz₀ f).1.val x.1) (P ×ˢ puncturedDisc r) := by
  obtain ⟨S⟩ := Data.nonempty hr hP f.property.1 hz₀
  have hs := split_values hP hr hz₀ f S
  rintro ⟨p,z⟩ hx
  have hd := derivative_eqOn (hP.prod puncturedOpen) hs.2 (0,1) hx
  change z * applyAt (split hP hr hz₀ f).2.val (0,1) (p,z) =
    f.val (p,z) - (split hP hr hz₀ f).1.val p
  rw [hd, hs.1 hx.1]
  exact S.equation p hx.1 z hx.2

#print axioms split_euler
#print axioms split_tangent
#print axioms euler_split

end CodexAIGC.PuncturedDiscEulerOperator
