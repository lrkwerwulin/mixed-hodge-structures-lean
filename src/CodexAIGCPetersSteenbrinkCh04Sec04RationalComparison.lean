import CodexAIGCPetersSteenbrinkCh04Sec04Infinity

/-! Corollary 4.17: the actual rational derived zigzag and equality of the
rational structure and shifted weight filtration on ordinary cohomology. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison

theorem exists_koszulInfinityConstantUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! u : constantComplex ℚ X.space ⟶ koszulInfinity D,
      ∀ (V : Opens X.space) (r : ℚ),
        ((((HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (constantSheaf ℚ X.space)).inv ≫ u.f 0).hom.app (op V)).hom
            (((constantSectionUnit ℚ X.space).app (op V)).hom r)) =
        (((koszulToInfinity D 0).f 0).hom.app (op V)).hom
          (((((koszulModel D 0).complex.extendXIso ComplexShape.embeddingUpNat
            (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv.hom.app
              (op V)).hom
                (r • (koszulModel D 0).toKoszulTerms.pure 0 (by omega) V
                  Fin.elim0 Fin.elim0))) := by sorry

def koszulInfinityConstantUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_koszulInfinityConstantUnit D)

def openKoszulInfinityPlus {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  inverseImagePlus ℚ D.inclusion (koszulInfinityPlus D)

theorem exists_openKoszulConstantUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! u : constantComplex ℚ (TopCat.of D.openComplement) ⟶ (openKoszulInfinityPlus D).obj,
      u.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (constantSheaf ℚ (TopCat.of D.openComplement))).hom ≫
        inverseImageConstant ℚ D ≫
        (TopCat.Sheaf.pullback (ModuleCat ℚ) D.inclusion).map
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (constantSheaf ℚ X.space)).inv ≫
        (inverseImageComplexMap ℚ D.inclusion (koszulInfinityConstantUnit D)).f 0 :=
  by sorry

def openKoszulConstantUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_openKoszulConstantUnit D)

theorem openKoszulConstantUnit_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (openKoszulConstantUnit D) := by sorry

def derivedOpenKoszulPlus {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  derivedDirectImagePlus ℚ D.inclusion (openKoszulInfinityPlus D)

def koszulDirectAdjunctionUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    koszulInfinity D ⟶
      directImageComplex ℚ D.inclusion (openKoszulInfinityPlus D).obj :=
  CochainComplex.ofHom (fun n =>
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℚ) D.inclusion).unit.app
      ((koszulInfinity D).X n)) (by sorry)

def koszulDerivedAdjunction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    koszulInfinityPlus D ⟶ derivedOpenKoszulPlus D :=
  ⟨koszulDirectAdjunctionUnit D ≫
    directImageToDerived ℚ D.inclusion (openKoszulInfinityPlus D)⟩

theorem koszulDerivedAdjunction_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (koszulDerivedAdjunction D).hom := by sorry

theorem exists_openGodementKoszulLift {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ g : extendNat (godementConstantNat ℚ (TopCat.of D.openComplement)) ⟶
      nativePlusInjectiveComplex ℚ (TopCat.of D.openComplement) (openKoszulInfinityPlus D),
      godementConstantAugmentation ℚ (TopCat.of D.openComplement) ≫ g =
        openKoszulConstantUnit D ≫
          injectiveAugmentation ℚ (TopCat.of D.openComplement) (openKoszulInfinityPlus D) :=
  by sorry

def godementToDerivedKoszul {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    godementDirectImagePlus ℚ D ⟶ derivedOpenKoszulPlus D :=
  ⟨directImageComplexMap ℚ D.inclusion
    (Classical.choose (exists_openGodementKoszulLift D))⟩

theorem godementToDerivedKoszul_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (godementToDerivedKoszul D).hom := by sorry

theorem koszulDerivedHyper_isIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    IsIso ((hypercohomologyComparisonFunctor X.space ℚ k).map
      (koszulDerivedAdjunction D)) := by sorry

theorem godementDerivedKoszulHyper_isIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    IsIso ((hypercohomologyComparisonFunctor X.space ℚ k).map
      (godementToDerivedKoszul D)) := by sorry

/-- Fixed by the genuine derived adjunction and constant augmentation zigzag. -/
def koszulInfinityRationalIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    (hypercohomologyComparisonFunctor X.space ℚ k).obj (koszulInfinityPlus D) ≅
      ordinaryCohomology ℚ (TopCat.of D.openComplement) k := by
  letI := koszulDerivedHyper_isIso D k
  letI := godementDerivedKoszulHyper_isIso D k
  exact asIso ((hypercohomologyComparisonFunctor X.space ℚ k).map
    (koszulDerivedAdjunction D)) ≪≫
    (asIso ((hypercohomologyComparisonFunctor X.space ℚ k).map
      (godementToDerivedKoszul D))).symm ≪≫ godementOpenCohomologyIso ℚ D k

def koszulInfinityLogComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    SourceLinearSheafComparison X.space (algebraMap ℚ ℂ)
      (koszulInfinityPlus D) (logarithmicPlus D) where
  intermediate := restrictPlus X.space (algebraMap ℚ ℂ) (logarithmicPlus D)
  first := ⟨koszulInfinityPhi D⟩
  shape := .nil
  tail := .nil _

def koszulInfinityLogMate {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    ℂ ⊗[ℚ] hypercohomology ℚ X.space (koszulInfinityPlus D) k →ₗ[ℂ]
      hypercohomology ℂ X.space (logarithmicPlus D) k :=
  (sourceLinearSheafHypercohomologyMate X.space (algebraMap ℚ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
    (koszulInfinityLogComparison D) k).hom.comp
      (NativeScalarExtension.tensorEquiv (S := ℂ)
        (hypercohomology ℚ X.space (koszulInfinityPlus D) k)).symm.toLinearMap

/-- Corollary 4.17: equality of the actual rational structures, expressed by
commutativity of the canonically normalized complex comparison maps. -/
theorem corollary_4_17_rational {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    koszulInfinityLogMate C.divisor.analytic k =
      (rationalLogComparison C k).toLinearMap.comp
        (((godementOpenCohomologyIso ℚ C.divisor.analytic k).inv.hom.comp
          (koszulInfinityRationalIso C.divisor.analytic k).hom.hom).baseChange ℂ) := by sorry

/-- The same MHS weight on H^k uses W_(m-k) of K_infinity, not W_m. -/
theorem corollary_4_17_weight {U : SmoothVariety}
    (C : GoodCompactification U) (k m : ℤ) :
    (hypercohomologyImage (koszulInfinityPlus C.divisor.analytic)
      ((koszulInfinityWeight C.divisor.analytic).step (m-k)) k).map
        (koszulInfinityRationalIso C.divisor.analytic k).hom.hom =
          (cohomologyMHS C k).weight.step m := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
