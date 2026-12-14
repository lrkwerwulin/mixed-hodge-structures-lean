import CodexAIGCSmoothNativePullbackCore
import CodexAIGCPetersSteenbrinkCh04Sec02Statements

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.SmoothNativePullback
open MixedHodge MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
theorem complex_identification (k : ℕ) :
    (CoefficientContinuousCore.pullback ℂ f k).hom = cohomologyPullbackComplex X Y f hf k := by
  have he := continuous_eq_deRham f hf k
  apply (Classical.choose_spec (exists_cohomologyPullbackComplex X Y f hf k)).2
  intro a ha
  rw [he]
  exact SmoothDeRhamPullback.class_formula X Y f hf k a ha

end CodexAIGC.SmoothNativePullback
