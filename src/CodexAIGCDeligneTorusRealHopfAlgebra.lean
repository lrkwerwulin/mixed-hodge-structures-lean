import CodexAIGCDeligneTorusRealAntipodeLaws

/-! The invariant coordinate algebra carries the genuinely descended
real Hopf structure, with all laws reflected from the native complex
coordinate Hopf algebra through injective canonical tensor maps. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

instance realCoordinatesCoalgebra : Coalgebra ℝ realCoordinates where
  comul := realCoordinateComul
  counit := realCoordinateCounit
  coassoc := by
    ext a
    exact realCoordinateComul_coassoc a
  rTensor_counit_comp_comul := by
    ext a
    exact realCoordinateCounit_left a
  lTensor_counit_comp_comul := by
    ext a
    exact realCoordinateCounit_right a

instance realCoordinatesBialgebra : Bialgebra ℝ realCoordinates :=
  Bialgebra.mk' ℝ realCoordinates
    (map_one (realPointEvaluation 1))
    (fun {a b} => map_mul (realPointEvaluation 1) a b)
    realCoordinateComul_one
    (fun {a b} => realCoordinateComul_mul a b)

instance realCoordinatesHopfAlgebra : HopfAlgebra ℝ realCoordinates where
  antipode := realCoordinateAntipode
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext
    intro a
    exact realCoordinateAntipode_left a
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext
    intro a
    exact realCoordinateAntipode_right a

end CodexAIGC.MixedHodge.ComplexDeligneTorus
