import CodexAIGCSmoothContinuousGlobalQuasiIso
import CodexAIGCSmoothSingularRawDerivedComparison
import CodexAIGCContinuousSingularRawDerivedComparison
import CodexAIGCManifoldClassicalLocalContractibility

/-! Genuine de Rham cohomology comparison with native continuous real
singular cohomology: actual smooth integration followed by the inverse of
the actual continuous-to-smooth restriction isomorphism. This does not yet
assert compatibility with the canonical cup product. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeModuleSheaves ManifoldDifferentialForms ContinuousSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def manifoldContinuousDeRhamCohomologyIso (n : ℕ) :
    (manifoldDeRhamComplex (M := M) I).homology n ≅
      (continuousSingularCochainComplex (M := M)).homology n :=
  integrationCohomologyIso (M := M) I n ≪≫
    (smoothContinuousCohomologyIso (M := M) I n).symm

lemma manifoldContinuousDeRhamCohomologyIso_restriction (n : ℕ) :
    (manifoldContinuousDeRhamCohomologyIso (M := M) I n).hom ≫
      HomologicalComplex.homologyMap (smoothSingularCochainRestriction (M := M) I) n =
    HomologicalComplex.homologyMap (integrationCochainMap (M := M) I) n := by
  change ((integrationCohomologyIso I n).hom ≫
      (smoothContinuousCohomologyIso I n).inv) ≫
      (smoothContinuousCohomologyIso I n).hom = (integrationCohomologyIso I n).hom
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

def manifoldContinuousSingularCohomologyDerivedIso (n : ℕ) :
    (continuousSingularCochainComplex (M := M)).homology n ≅
      (nativeDerivedGlobalSections ℝ (TopCat.of M) n).obj
        (nativeManifoldConstantRealSheaf (M := M)) := by
  letI : MetrizableSpace M := Manifold.metrizableSpace I M
  exact continuousSingularCohomologyDerivedGlobalSectionsIso
      (manifold_locallyContractible I) n ≪≫
    (nativeDerivedGlobalSections ℝ (TopCat.of M) n).mapIso
      (liftedRealConstantSheafIso M).symm

end CodexAIGC.MixedHodge.SmoothSingular
