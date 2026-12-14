import CodexAIGCScalarPoleDerivativeIdentity
import CodexAIGCCoordinateProductDense
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Filter
open scoped Topology
namespace CodexAIGC.CoordinatePoleIdentity
open AlternatingCoordinateExpansion ContinuousAlternatingMap ComplexAlternatingWedge

def product {d : ℕ} (S : Finset (Fin d)) (z : E d) : ℂ := ∏ i ∈ S, z i

theorem product_analytic {d : ℕ} (S : Finset (Fin d)) (z : E d) :
    AnalyticAt ℂ (product S) z := by
  exact Finset.analyticAt_fun_prod S (fun i _ =>
    (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt z)

theorem identity {d p : ℕ} (S : Finset (Fin d)) (x : E d)
    (A B : E d → Alt p (E d)) (C : E d → Alt (p+1) (E d))
    (hB : AnalyticAt ℂ B x) (hC : AnalyticAt ℂ C x)
    (hA : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → AnalyticAt ℂ A z)
    (hBA : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → B z = product S z • A z)
    (hCA : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → C z = product S z • extDeriv A z) :
    ∀ᶠ z in 𝓝 x, product S z • extDeriv B z =
      alternatizeUncurryFin ((fderiv ℂ (product S) z).smulRight (B z)) + product S z • C z := by
  let L : E d → Alt (p+1) (E d) := fun z => product S z • extDeriv B z
  let R : E d → Alt (p+1) (E d) := fun z =>
    alternatizeUncurryFin ((fderiv ℂ (product S) z).smulRight (B z)) + product S z • C z
  have hDB : AnalyticAt ℂ (extDeriv B) x := by
    change AnalyticAt ℂ (fun z => (alternatizeUncurryFinCLM ℂ (E d) ℂ)
      (fderiv ℂ B z)) x
    exact ((alternatizeUncurryFinCLM ℂ (E d) ℂ).analyticAt _).comp hB.fderiv
  have hFB : AnalyticAt ℂ (fun z => (fderiv ℂ (product S) z).smulRight (B z)) x := by
    have hbil : AnalyticAt ℂ
        (fun y : (E d →L[ℂ] ℂ) × Alt p (E d) => y.1.smulRight y.2)
        (fderiv ℂ (product S) x, B x) := by
      convert ContinuousLinearMap.analyticAt_bilinear
        (𝕜 := ℂ) (E := E d →L[ℂ] ℂ) (F := Alt p (E d))
        (G := E d →L[ℂ] Alt p (E d))
        (ContinuousLinearMap.smulRightL ℂ (E d) (Alt p (E d)))
        (fderiv ℂ (product S) x, B x) using 1
      funext y
      ext w
      rfl
    convert hbil.comp (f := fun z => (fderiv ℂ (product S) z, B z))
      ((product_analytic S x).fderiv.prod hB) using 1
    rfl
  have hL : AnalyticAt ℂ L x := (product_analytic S x).smul hDB
  have hR : AnalyticAt ℂ R x :=
    by
      convert (((alternatizeUncurryFinCLM ℂ (E d) ℂ).analyticAt _).comp hFB).add
        ((product_analytic S x).smul hC) using 1
      rfl
  have hoff : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → L z=R z := by
    filter_upwards [hA,hBA.eventually_nhds,hCA] with z hAz hBAz hCAz hn
    have hEq : B =ᶠ[𝓝 z] (fun w => product S w • A w) := by
      filter_upwards [hBAz,(product_analytic S z).continuousAt.eventually_ne hn]
        with w hw hwn
      exact hw hwn
    exact ScalarPoleDerivativeIdentity.identity (product S) A B C z
      (product_analytic S z).differentiableAt (hAz hn).differentiableAt hEq (hCAz hn)
  filter_upwards [hL.eventually_continuousAt,hR.eventually_continuousAt,hoff.eventually_nhds]
    with z hLz hRz hz
  exact CoordinateProductDense.extend_equality S z hLz hRz hz

end CodexAIGC.CoordinatePoleIdentity
