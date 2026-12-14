import CodexAIGCCubeFaceDifferential

/-! Actual affine face pullback coefficients agree with deleted-frame
traces. The only analytic hypothesis is differentiability of the map
at the actual face point, suitable for an open-neighborhood extension. -/
noncomputable section
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem cubeFace_composite_coefficient (n : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin (n+1)) (a : ℝ) (x : Fin n → ℝ)
    (f : (Fin (n+1) → ℝ) → F)
    (hf : DifferentiableAt ℝ f (i.insertNth a x))
    (η : F → F [⋀^Fin n]→L[ℝ] ℝ) :
    η (f (i.insertNth a x))
      (fun k => fderiv ℝ (fun y : Fin n → ℝ => f (i.insertNth a y))
        x (Pi.single k 1)) =
    η (f (i.insertNth a x))
      (fun k => fderiv ℝ f (i.insertNth a x) (Pi.single (i.succAbove k) 1)) := by
  have hc := hf.hasFDerivAt.comp x (cubeFaceInsert_hasFDerivAt n i a x)
  have he : fderiv ℝ (fun y : Fin n → ℝ => f (i.insertNth a y)) x =
      (fderiv ℝ f (i.insertNth a x)).comp (cubeFaceDerivative n i) := by
    simpa only [Function.comp_def] using hc.fderiv
  rw [he]
  congr 1
  funext k
  rw [ContinuousLinearMap.comp_apply, cubeFaceDerivative_coordinate]

end CodexAIGC.MixedHodge.SmoothSingular
