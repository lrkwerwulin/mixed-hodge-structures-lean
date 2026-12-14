import CodexAIGCLiteralTateInclusion
import CodexAIGCPetersSteenbrinkCh04Sec03Comparison
import CodexAIGCPetersSteenbrinkCh04CohomologyComparison
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

/-! IV.3: integral residue comparison, the actual weight-m Hodge complex,
and Proposition-Definition 4.11 as the existing native MHC structure.
No finiteness, strictness or purity conclusion is an input hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison

theorem residueSumTarget_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    ∃ n : ℤ, (residueSumTarget D m).IsStrictlyGE n := by
  let A := multipleIntersectionModel D m
  let C : CochainComplex.Plus (ModuleSheaf ℂ A.analytic.space) :=
    ⟨holomorphicDeRham A.analytic, ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
      ((holomorphicDeRhamNat A.analytic).extend ComplexShape.embeddingUpNat) 0)⟩⟩
  exact shiftPlus_bounded ℂ X.space (directImagePlus ℂ A.map C) (-(m : ℤ))

def residueSumPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨residueSumTarget D m, residueSumTarget_bounded D m⟩

def integralResiduePlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    CochainComplex.Plus (ModuleSheaf IntegerCoefficients X.space) :=
  ⟨integralResidueTarget D m, integralResidueTarget_bounded D m⟩

def integralResidueTermIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    (integralResidueTarget D m).X m ≅
      (TopCat.Sheaf.pushforward (ModuleCat IntegerCoefficients)
        (multipleIntersectionModel D m).map).obj
        (latticeConstantSheaf IntegerCoefficients (multipleIntersectionModel D m).analytic.space
          (-(m : ℤ))) :=
  (CochainComplex.shiftFunctorObjXIso
    (directImageComplex IntegerCoefficients (multipleIntersectionModel D m).map
      (latticeConstantComplex IntegerCoefficients (multipleIntersectionModel D m).analytic.space
        (-(m : ℤ)))) (-(m : ℤ)) m 0 (by omega)) ≪≫
  (TopCat.Sheaf.pushforward (ModuleCat IntegerCoefficients)
    (multipleIntersectionModel D m).map).mapIso
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (latticeConstantSheaf IntegerCoefficients (multipleIntersectionModel D m).analytic.space
          (-(m : ℤ))))

def residueSumDegreeZeroIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    (residueSumTarget D m).X (m : ℤ) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (multipleIntersectionModel D m).map).obj
        (holomorphicFormSheaf (multipleIntersectionModel D m).analytic 0) := by
  simpa only [Nat.add_zero] using residueSumTermIso D m 0

def latticeSectionUnit (R : Subring ℝ) (T : TopCat) (w : ℤ) :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app
    ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R (TateComplexLattice.Carrier R w)))

/-- The bottom horizontal arrow of Lemma 4.9(2): inclusion of the literal
Z(-m) lattice in C, followed by the actual de Rham constant augmentation. -/
def LatticeResidueLaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)
    (u : integralResidueTarget D m ⟶
      (restrictComplex X.space (algebraMap IntegerCoefficients ℂ)).obj (residueSumTarget D m)) :
    Prop :=
  ∀ (V : Opens X.space) (t : TateComplexLattice.Carrier IntegerCoefficients (-(m : ℤ))),
    ((((integralResidueTermIso D m).inv ≫ u.f m ≫
      (restrict X.space (algebraMap IntegerCoefficients ℂ)).map
        (residueSumDegreeZeroIso D m).hom).hom.app (op V)).hom)
      (((latticeSectionUnit IntegerCoefficients (multipleIntersectionModel D m).analytic.space
        (-(m : ℤ))).app
          (op (Opens.comap (multipleIntersectionModel D m).map.hom V))).hom t) =
    (((holomorphicSectionUnit (multipleIntersectionModel D m).analytic 0).app
      (op (Opens.comap (multipleIntersectionModel D m).map.hom V))).hom
        (holomorphicConstantForm (multipleIntersectionModel D m).analytic
          (Opens.comap (multipleIntersectionModel D m).map.hom V) (t : ℂ)))

theorem exists_latticeResidueComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    ∃! u : integralResidueTarget D m ⟶
      (restrictComplex X.space (algebraMap IntegerCoefficients ℂ)).obj (residueSumTarget D m),
      LatticeResidueLaw D m u := by
  exact CodexAIGC.ResidueTateComparison.exists_comparison
    (multipleIntersectionModel D m).map _ (algebraMap IntegerCoefficients ℂ) m
    (CodexAIGC.ResidueCleanLocus.dense D m) (CodexAIGC.ResidueCleanLocus.refine_open D m)
    (CodexAIGC.ResidueTateComparison.literalInclusion IntegerCoefficients (-(m : ℤ)))

def latticeResidueComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :=
  Classical.choose (exists_latticeResidueComparison D m)

def restrictedGradedResidue {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    restrictPlus X.space (algebraMap IntegerCoefficients ℂ)
      (weightedGradedPlus (logBifiltered D).weightFrontend m) ⟶
    restrictPlus X.space (algebraMap IntegerCoefficients ℂ) (residueSumPlus D m) :=
  ⟨(restrictComplex X.space (algebraMap IntegerCoefficients ℂ)).map (gradedResidue D m)⟩

theorem restrictedGradedResidue_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    QuasiIso (restrictedGradedResidue D m).hom := by
  letI : IsIso (gradedResidue D m) := lemma_4_6_graded_isomorphism D m
  change QuasiIso ((restrictComplex X.space (algebraMap IntegerCoefficients ℂ)).map (gradedResidue D m))
  infer_instance

def tateGradedComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    SourceLinearSheafComparison X.space (algebraMap IntegerCoefficients ℂ)
      (integralResiduePlus D m) (weightedGradedPlus (logBifiltered D).weightFrontend m) where
  intermediate := restrictPlus X.space (algebraMap IntegerCoefficients ℂ) (residueSumPlus D m)
  first := ⟨latticeResidueComparison D m⟩
  shape := .backward .nil
  tail := .backward (restrictedGradedResidue D m)
    (restrictedGradedResidue_quasiIso D m) (.nil _)

/-- Lemma 4.9(2), integral residue identification and its entire commutative
comparison square. The normalizing arrow is not an arbitrary scalar. -/
theorem lemma_4_9_2 {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    let W := CochainComplex.Plus.quasiIso (ModuleSheaf IntegerCoefficients X.space)
    ∃ e : W.Q.obj (weightedGradedPlus
      (canonicalFiltered (godementDirectImagePlus IntegerCoefficients D)) m) ≅
        W.Q.obj (integralResiduePlus D m),
      e.hom ≫ (tateGradedComparison D m).realize W.Q
        (plusLocalization_inverts X.space IntegerCoefficients) =
      ((hodgeDeRhamBeta D (algebraMap IntegerCoefficients ℂ)).graded m).realize
        W.Q (plusLocalization_inverts X.space IntegerCoefficients) := by sorry

theorem lemma_4_9_2_cohomology_sheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    Nonempty ((godementDirectImageConstant IntegerCoefficients D).homology m ≅
      (TopCat.Sheaf.pushforward (ModuleCat IntegerCoefficients)
        (multipleIntersectionModel D m).map).obj
          (latticeConstantSheaf IntegerCoefficients (multipleIntersectionModel D m).analytic.space
            (-(m : ℤ)))) := by sorry

/-- Lemma 4.9(3). All conditions are OUTPUT proofs of the existing native
Hodge-complex structure. F is the induced stupid filtration, shifted on residues. -/
def lemma_4_9_3 {U : SmoothVariety} (C : GoodCompactification U) (m : ℕ) :
    NativeGeneralSheafHodgeComplex IntegerCoefficients C.ambient.analytic.space m where
  source := integralResiduePlus C.divisor.analytic m
  native := (logBifiltered C.divisor.analytic).gradedSingleFilteredSheafComplex m
  comparison := tateGradedComparison C.divisor.analytic m
  comparison_sheaf_iso := by sorry
  comparison_induced_structure := by sorry
  cohomology_finite := by sorry
  differential_strict := by sorry
  cohomology_pure := by sorry

/-- Proposition-Definition 4.11. This is the original native MHC, with
Z retained through its literal real-subring presentation and Q identified
by the proven ring equivalence, not a parallel Hodge-complex category. -/
def hodgeDeRhamSheafMHC {U : SmoothVariety} (C : GoodCompactification U) :
    NativeGeneralSheafMixedHodgeComplex IntegerCoefficients C.ambient.analytic.space where
  source := godementDirectImagePlus IntegerCoefficients C.divisor.analytic
  rationalized := canonicalFiltered (godementDirectImagePlus RationalCoefficients C.divisor.analytic)
  native := logBifiltered C.divisor.analytic
  firstComparison := .direct ⟨godementCoefficient C.divisor.analytic
    (algebraMap IntegerCoefficients RationalCoefficients)⟩
  firstComparison_sheaf_iso := by sorry
  secondComparison := hodgeDeRhamBeta C.divisor.analytic (algebraMap RationalCoefficients ℂ)
  secondComparison_graded_sheaf_iso := by sorry
  graded_comparison_induced_structure := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry
  cohomology_finite := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
