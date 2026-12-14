import CodexAIGCPetersSteenbrinkCh04Sec03MixedHodgeComplexes
import CodexAIGCHypercohomologyWeight
import CodexAIGCSheafFilteredQuasiIsoDetection
import CodexAIGCFieldMixedGrothendieckGroup
import CodexAIGCCoefficientPureGrothendieckRing
import CodexAIGCFieldMixedMapTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison

def forgetWeightedPlusFunctor {R : Type} [CommRing R] {T : TopCat} :
    BoundedFiltered R T ⥤ CochainComplex.Plus (ModuleSheaf R T) where
  obj C := C.toPlus
  map g := ⟨g.chainMap⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

theorem forgetWeightedPlusFunctor_quasiIso {R : Type} [CommRing R] {T : TopCat}
    {C E : BoundedFiltered R T} (g : C ⟶ E) (hg : FilteredQuasiIso R T g) :
    QuasiIso ((forgetWeightedPlusFunctor (R := R) (T := T)).map g).hom := by
  exact CodexAIGC.SheafFilteredQuasiIsoDetection.quasiIso_of_graded R T g hg

def hodgeDeRhamBetaUnderlying {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (f : R →+* ℂ) :
    SourceLinearSheafComparison X.space f (godementDirectImagePlus R D) (logarithmicPlus D) :=
  (hodgeDeRhamBeta D f).map forgetWeightedPlusFunctor
    (fun g hg => forgetWeightedPlusFunctor_quasiIso g hg)

def logSingleFiltered {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    SingleFilteredSheafComplex (X := X.space) where
  source := logarithmicPlus D
  hodge := logHodge D

abbrev RationalHypercohomology {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :=
  hypercohomology ℚ C.ambient.analytic.space (godementDirectImagePlus ℚ C.divisor.analytic) k

instance rationalHypercohomologyFinite {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    FiniteDimensional ℚ (RationalHypercohomology C k) := by sorry

instance complementCohomologyFinite {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    FiniteDimensional ℚ
      (ordinaryCohomology ℚ (TopCat.of C.divisor.analytic.openComplement) k) := by sorry

theorem rationalLogMate_isIso {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate C.ambient.analytic.space (algebraMap ℚ ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
      (hodgeDeRhamBetaUnderlying C.divisor.analytic (algebraMap ℚ ℂ)) k) := by sorry

def rationalLogComparison {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    ℂ ⊗[ℚ] (RationalHypercohomology C k) ≃ₗ[ℂ]
      hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k := by
  letI := rationalLogMate_isIso C k
  exact (NativeScalarExtension.tensorEquiv (S := ℂ) (RationalHypercohomology C k)).symm.trans
    (asIso (sourceLinearSheafHypercohomologyMate C.ambient.analytic.space (algebraMap ℚ ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
      (hodgeDeRhamBetaUnderlying C.divisor.analytic (algebraMap ℚ ℂ)) k)).toLinearEquiv

/-- Unshifted complex tau becomes W_(m-k) on H^k. -/
def rationalCohomologyWeightStep {U : SmoothVariety}
    (C : GoodCompactification U) (k m : ℤ) : Submodule ℚ (RationalHypercohomology C k) :=
  hypercohomologyImage (godementDirectImagePlus ℚ C.divisor.analytic)
    ((canonicalWeight (godementDirectImageConstant ℚ C.divisor.analytic)).step (m-k)) k

theorem exists_rationalCohomologyWeight {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    ∃ W : IncreasingFiltration ℚ (RationalHypercohomology C k),
      ∀ m, W.step m = rationalCohomologyWeightStep C k m := by
  let B := godementDirectImagePlus ℚ C.divisor.analytic
  let W := CodexAIGC.HypercohomologyWeight.weight B
    (canonicalWeight (godementDirectImageConstant ℚ C.divisor.analytic)) k
  refine ⟨W.shift (-k),?_⟩
  intro m
  exact CodexAIGC.HypercohomologyWeight.weight_step B
    (canonicalWeight (godementDirectImageConstant ℚ C.divisor.analytic)) k (m-k)

def rationalCohomologyWeight {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :=
  Classical.choose (exists_rationalCohomologyWeight C k)

/-- The canonical MHS of IV.11 on the actual rational hypercohomology model. -/
def canonicalHyperMHS {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    FieldMixedHodgeStructure ℚ (RationalHypercohomology C k) where
  weight := rationalCohomologyWeight C k
  hodge := ((logSingleFiltered C.divisor.analytic).hypercohomologyHodge k).comap
    (rationalLogComparison C k).toLinearMap (rationalLogComparison C k).injective
  graded_pure := by sorry

/-- Transport uses the actual Godement/constant augmentation comparison,
not an arbitrarily selected linear isomorphism. -/
def cohomologyMHS {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    FieldMixedHodgeStructure ℚ
      (ordinaryCohomology ℚ (TopCat.of C.divisor.analytic.openComplement) k) where
  weight := {
    step := fun m => ((canonicalHyperMHS C k).weight.step m).map
      (godementOpenCohomologyIso ℚ C.divisor.analytic k).hom.hom
    monotone := by
      intro a b h
      exact Submodule.map_mono ((canonicalHyperMHS C k).weight.monotone h)
    bounded := ((canonicalHyperMHS C k).weight.map
      (godementOpenCohomologyIso ℚ C.divisor.analytic k).hom.hom
      (godementOpenCohomologyIso ℚ C.divisor.analytic k).toLinearEquiv.surjective).bounded }
  hodge := {
    step := fun p => ((canonicalHyperMHS C k).hodge.step p).map
      ((godementOpenCohomologyIso ℚ C.divisor.analytic k).hom.hom.baseChange ℂ)
    antitone := by
      intro a b h
      exact Submodule.map_mono ((canonicalHyperMHS C k).hodge.antitone h)
    bounded := ((canonicalHyperMHS C k).hodge.map
      ((godementOpenCohomologyIso ℚ C.divisor.analytic k).hom.hom.baseChange ℂ)
      (by
        let e : RationalHypercohomology C k ≃ₗ[ℚ]
            ordinaryCohomology ℚ (TopCat.of C.divisor.analytic.openComplement) k :=
          (godementOpenCohomologyIso ℚ C.divisor.analytic k).toLinearEquiv
        have h := (e.baseChange ℚ ℂ _ _).surjective
        change Function.Surjective (e.toLinearMap.baseChange ℂ) at h
        exact h)).bounded }
  graded_pure := by
    exact (CodexAIGC.MixedHodge.FieldMixedMapTransport.push (canonicalHyperMHS C k)
      (godementOpenCohomologyIso ℚ C.divisor.analytic k).toLinearEquiv).graded_pure

theorem proposition_4_11_weight_formula {U : SmoothVariety}
    (C : GoodCompactification U) (k m : ℤ) :
    (cohomologyMHS C k).weight.step m =
      (rationalCohomologyWeightStep C k m).map
        (godementOpenCohomologyIso ℚ C.divisor.analytic k).hom.hom := by
  change ((rationalCohomologyWeight C k).step m).map _ = _
  exact congrArg (fun P => P.map
    (godementOpenCohomologyIso ℚ C.divisor.analytic k).hom.hom)
      (Classical.choose_spec (exists_rationalCohomologyWeight C k) m)

theorem proposition_4_11_complex_weight_formula {U : SmoothVariety}
    (C : GoodCompactification U) (k m : ℤ) :
    LinearMap.range ((rationalLogComparison C k).toLinearMap.comp
      ((rationalCohomologyWeightStep C k m).subtype.baseChange ℂ)) =
      logCohomologyWeight C.divisor.analytic k m := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
