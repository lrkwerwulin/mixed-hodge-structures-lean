import CodexAIGCTwoTorusSmoothVariety
import CodexAIGCPetersSteenbrinkCh04Sec05Invariance
import CodexAIGCPetersSteenbrinkCh04SheafCohomology

/-! Example 4.19 as an existence statement about actual algebraic varieties
and their canonical MHS. The non-split bundle construction is its pending
proof, not a placeholder definition used in lieu of an algebraic variety. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

structure AnalyticBiholomorphism (X Y : AnalyticManifold) where
  homeomorphism : X.space ≃ₜ Y.space
  holomorphic : IsHolomorphicMap X Y
    (TopCat.ofHom ⟨homeomorphism,homeomorphism.continuous⟩)
  inverse_holomorphic : IsHolomorphicMap Y X
    (TopCat.ofHom ⟨homeomorphism.symm,homeomorphism.symm.continuous⟩)

def twoDimensionalTorusScheme : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (AddMonoidAlgebra ℂ (Fin 2 → ℤ)))

structure AlgebraicTwoTorusModel where
  variety : SmoothVariety
  schemeIso : variety.scheme ≅ twoDimensionalTorusScheme
  dimension : variety.analytic.dimension=2

theorem exists_algebraicTwoTorusModel : Nonempty AlgebraicTwoTorusModel := by
  exact ⟨⟨CodexAIGC.TwoTorusSmoothVariety.variety, CodexAIGC.TwoTorusSmoothVariety.schemeIso,
    CodexAIGC.TwoTorusSmoothVariety.dimension⟩⟩

def standardAlgebraicTwoTorus := (Classical.choice exists_algebraicTwoTorusModel).variety

/-- A pointed connected smooth projective curve of genus one.
The genus is actual coherent/analytic O-cohomology, not a named carrier. -/
structure EllipticCurveModel where
  curve : ProjectiveVariety
  dimension : curve.variety.analytic.dimension=1
  point : curve.variety.analytic.space
  connected : ConnectedSpace curve.variety.analytic.space
  genus : Module.finrank ℂ
    (sheafCohomology ℂ (holomorphicFormSheaf curve.variety.analytic 0) 1)=1

/-- Serre's example: the same complex manifold carries algebraic structures
whose H^1 has different pure weights. The torus is literally Spec C[Z^2]. -/
theorem example_4_19 :
    ∃ E : EllipticCurveModel, ∃ U : SmoothVariety,
      ∃ p : VarietyMorphism U E.curve.variety,
        Nonempty (AnalyticBiholomorphism U.analytic standardAlgebraicTwoTorus.analytic) ∧
        IsIso (varietyHodgePullback p 1) ∧
        Module.finrank ℚ (ordinaryCohomology ℚ U.analytic.space 1)=2 ∧
        MHSHasPureWeight (varietyMHS U 1) 1 ∧
        MHSHasPureWeight (varietyMHS standardAlgebraicTwoTorus 1) 2 ∧
        IsEmpty (varietyMHSCat U 1 ≅ varietyMHSCat standardAlgebraicTwoTorus 1) := by sorry

theorem algebraicTwoTorus_H1_weight :
    MHSHasPureWeight (varietyMHS standardAlgebraicTwoTorus 1) 2 := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
