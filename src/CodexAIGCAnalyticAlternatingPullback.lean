import CodexAIGCComplexAlternatingWedge
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.AnalyticAlternatingPullback
variable {E F T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup T] [NormedSpace ℂ T]

instance finiteMultilinear (p : ℕ) : FiniteDimensional ℂ (E [×p]→L[ℂ] ℂ) := by
  let f : (E [×p]→L[ℂ] ℂ) →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin p => E) ℂ := {
    toFun := fun a => a.toMultilinearMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro a b h
  ext v
  exact congrArg (fun m : MultilinearMap ℂ (fun _ : Fin p => E) ℂ => m v) h

def forget (p : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E [⋀^Fin p]→L[ℂ] ℂ) →L[ℂ] (E [×p]→L[ℂ] ℂ) :=
  ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℂ

theorem forget_injective (p : ℕ) : Function.Injective (forget p E) := by
  intro a b h
  ext v
  exact congrArg (fun m : E [×p]→L[ℂ] ℂ => m v) h

def retraction (p : ℕ) : (E [×p]→L[ℂ] ℂ) →L[ℂ] (E [⋀^Fin p]→L[ℂ] ℂ) :=
  (forget p E).toLinearMap.leftInverse.toContinuousLinearMap

theorem retraction_forget (p : ℕ) (a : E [⋀^Fin p]→L[ℂ] ℂ) :
    retraction (E := E) p (forget p E a) = a :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (forget_injective (E := E) p)) a

theorem analyticAt (p : ℕ) {a : T → (F [⋀^Fin p]→L[ℂ] ℂ)} {L : T → E →L[ℂ] F} {x : T}
    (ha : AnalyticAt ℂ a x) (hL : AnalyticAt ℂ L x) :
    AnalyticAt ℂ (fun z => (a z).compContinuousLinearMap (L z)) x := by
  have hLs : AnalyticAt ℂ (fun z (_ : Fin p) => L z) x := AnalyticAt.pi (fun _ => hL)
  have hA := ((forget p F).analyticAt (a x)).comp ha
  have hM := (ContinuousMultilinearMap.analyticAt_uncurry_compContinuousLinearMap
    (𝕜 := ℂ) (Fm := fun _ : Fin p => E) (Em := fun _ : Fin p => F) (G := ℂ)).comp₂ hLs hA
  have hM₀ : AnalyticAt ℂ (fun z =>
      (a z).toContinuousMultilinearMap.compContinuousLinearMap (fun _ : Fin p => L z)) x := hM
  have h : AnalyticAt ℂ (fun z => retraction (E := E) p
      ((a z).toContinuousMultilinearMap.compContinuousLinearMap (fun _ : Fin p => L z))) x :=
    AnalyticAt.comp
      (f := fun z => (a z).toContinuousMultilinearMap.compContinuousLinearMap (fun _ : Fin p => L z))
      (g := fun m => retraction (E := E) p m) ((retraction (E := E) p).analyticAt _) hM₀
  have he : (fun z => retraction (E := E) p
      ((a z).toContinuousMultilinearMap.compContinuousLinearMap (fun _ : Fin p => L z))) =
        (fun z => (a z).compContinuousLinearMap (L z)) := by
    funext z
    exact retraction_forget p ((a z).compContinuousLinearMap (L z))
  exact he ▸ h

end CodexAIGC.AnalyticAlternatingPullback
