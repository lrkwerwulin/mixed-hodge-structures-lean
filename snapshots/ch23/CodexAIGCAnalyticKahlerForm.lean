import CodexAIGCPetersSteenbrinkCh04Foundations

/-! Kähler forms on the existing complex analytic manifold model. -/

noncomputable section
open scoped ContDiff

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- Coordinate presentation of a genuine Kahler form.
J is multiplication by i on the real tangent space. Positivity is
omega(v,Jv)>0; J-invariance is the real (1,1) condition. -/
structure KahlerForm (X : AnalyticManifold) where
  form : Chart X → Coordinates X → (Coordinates X [⋀^Fin 2]→L[ℝ] ℝ)
  zero_outside : ∀ e z, z ∉ e.val.target → form e z = 0
  smooth : ∀ e, ContDiffOn ℝ ∞ (form e) e.val.target
  compatible : ∀ e f (x : X.space), x ∈ e.val.source → x ∈ f.val.source →
    ∀ v : Fin 2 → Coordinates X,
      form e (e.val x) v =
        form f (f.val x) (fun j =>
          fderiv ℝ (fun z => f.val (e.val.symm z)) (e.val x) (v j))
  type_one_one : ∀ e z, z ∈ e.val.target → ∀ v w : Coordinates X,
    form e z ![Complex.I • v, Complex.I • w] = form e z ![v,w]
  positive : ∀ e z, z ∈ e.val.target → ∀ v : Coordinates X, v ≠ 0 →
    0 < form e z ![v, Complex.I • v]
  closed : ∀ e z, z ∈ e.val.target → extDeriv (form e) z = 0

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
