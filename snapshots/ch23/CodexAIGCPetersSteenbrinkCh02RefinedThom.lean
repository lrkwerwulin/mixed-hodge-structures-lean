import CodexAIGCPetersSteenbrinkCh02ThomBettiComparison
import CodexAIGCPetersSteenbrinkCh02CycleSupports
import CodexAIGCPetersSteenbrinkCh02SupportedCoefficients
import CodexAIGCPetersSteenbrinkCh02DeRhamBetti
import CodexAIGCTateComplexLattice
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The normalized refinement and the diagram of Theorem 2.38. The
degree is twice the complex codimension. The left column uses forms on X. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Ch04 NativeModuleSheaves NativeSheafCoefficients

variable {X : AnalyticManifold} (Z : ClosedAnalyticSupport X) (d : ℕ)

private abbrev K := holomorphicDeRhamPlus X

private abbrev degree (d : ℕ) : ℤ := 2*(d : ℤ)

private def degreeTerm (X : AnalyticManifold) (d : ℕ) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨(HomologicalComplex.single _ (.up ℤ) (d : ℤ)).obj ((K (X := X)).obj.X d), ⟨d, by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i hi
      exact HomologicalComplex.isZero_single_obj_X (.up ℤ) (d : ℤ) ((K (X := X)).obj.X d) i (by omega)⟩⟩

private abbrev truncation (X : AnalyticManifold) (d : ℕ) :=
  supportedTruncation ℂ X.space (K (X := X)) d

private def truncationInclusion (X : AnalyticManifold) (d : ℕ) :
    truncation X d ⟶ K (X := X) :=
  ObjectProperty.homMk (deRhamTruncation X d).arrow

private def truncationProjection (X : AnalyticManifold) (d : ℕ) :
    truncation X d ⟶ degreeTerm X d :=
  supportedTruncationProjection ℂ X.space (K (X := X)) d

abbrev SupportedDeRhamCohomology :=
  (supportedHypercohomology ℂ X.space Z.complement (degree d)).obj (K (X := X))

/-- The group H^d_Z(X,Ω_X^d), using the isolated Ω^d term in degree d. -/
abbrev SupportedDolbeaultClassSpace :=
  (supportedHypercohomology ℂ X.space Z.complement (degree d)).obj (degreeTerm X d)

def refinedToDeRham : RefinedSupportCohomology Z d ⟶ SupportedDeRhamCohomology Z d :=
  (supportedHypercohomology ℂ X.space Z.complement (degree d)).map (truncationInclusion X d)

def refinedToDolbeault : RefinedSupportCohomology Z d ⟶ SupportedDolbeaultClassSpace Z d :=
  (supportedHypercohomology ℂ X.space Z.complement (degree d)).map (truncationProjection X d)

abbrev FundamentalHodgeClassSpace :=
  (hypercohomologyComparisonFunctor X.space ℂ (degree d)).obj (truncation X d)

def refineForgetSupports : RefinedSupportCohomology Z d ⟶ FundamentalHodgeClassSpace (X := X) d :=
  forgetSupports ℂ X.space Z.complement (truncation X d) (degree d)

/-- The two squares of the diagram on supported and ordinary
hypercohomology, with the actual truncation maps. -/
theorem refinedThom_diagram :
    let Γ := hypercohomologyComparisonFunctor X.space ℂ (degree d)
    refinedToDeRham Z d ≫ forgetSupports ℂ X.space Z.complement (K (X := X)) (degree d) =
      refineForgetSupports Z d ≫ Γ.map (truncationInclusion X d) ∧
    refinedToDolbeault Z d ≫ forgetSupports ℂ X.space Z.complement (degreeTerm X d) (degree d) =
      refineForgetSupports Z d ≫ Γ.map (truncationProjection X d) :=
  ⟨forgetSupports_naturality ℂ X.space Z.complement (truncationInclusion X d) (degree d),
    forgetSupports_naturality ℂ X.space Z.complement (truncationProjection X d) (degree d)⟩

private def coefficientAugmentation (X : AnalyticManifold) :
    constantPlus ℤ X.space ⟶ restrictPlus X.space (algebraMap ℤ ℂ) (K (X := X)) :=
  ObjectProperty.homMk
    (constantCoefficientComplex X.space (algebraMap ℤ ℂ) ≫
      (restrictComplex X.space (algebraMap ℤ ℂ)).map (holomorphicConstantAugmentation X))

/-- The map (II–12) on the supported integral class in the Tate lattice
basis. After the actual constant and de Rham maps it multiplies by (2πi)^d. -/
def integralThomComplexImage (τ : IntegralThomCohomology Z d) : SupportedDeRhamCohomology Z d :=
  let H := supportedHypercohomology ℤ X.space Z.complement (degree d)
  let e := supportedHypercohomologyRestriction X.space (algebraMap ℤ ℂ) Z.complement (K (X := X)) (degree d)
  TateComplexLattice.period d • e.hom (H.map (coefficientAugmentation X)
    ((integralThomToSupportedConstant Z d).hom τ))

/-- The analytic support is the actual complex-point image of a closed
subscheme in the specified smooth complex algebraic variety. -/
structure AlgebraicSupport (B : SmoothVariety) (Z : ClosedAnalyticSupport B.analytic) where
  scheme : Scheme
  inclusion : scheme ⟶ B.scheme
  closed : IsClosedImmersion inclusion
  points : ∀ x : B.analytic.space, x ∈ Z.carrier ↔
    ∃ y : ComplexPoint (inclusion ≫ B.toBase), y.val ≫ inclusion = (B.points x).val

/-- Theorem 2.38. The integer class is fixed by complex orientation, and
its supported de Rham image has a refined class in F^d. Projection and
forgetting support give the other three classes in the diagram. -/
theorem theorem_2_38_refinedThom (B : SmoothVariety) [CompactSpace B.analytic.space]
    (Z : ClosedAnalyticSupport B.analytic) (_ : AlgebraicSupport B Z) (d : ℕ)
    (_ : Z.HasPureCodimension d) (_ : Z.IsAnalyticallyIrreducible) :
    ∃ τ : IntegralThomCohomology Z d, IsOrientedIntegralThom Z d τ ∧
      ∃ τH : RefinedSupportCohomology Z d, refinedToDeRham Z d τH = integralThomComplexImage Z d τ := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
