import CodexAIGCNativeGlobalSectionsScalarComplexUnit
import CodexAIGCNativeScalarAdjointCohomologyDictionary

/-! Actual: the actual canonical Gamma mate on a bounded-below whole
sheaf complex gives the actual module adjoint on Hn. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma globalSectionsScalarComparison_cohomology_adjoint (hf : f.Flat)
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d n : ℤ) [K.IsStrictlyGE d] :
    letI := extendScalars_preservesHomology f hf
    (mappedCohomologyIso (ModuleCat.extendScalars f)
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj K) n).inv ≫
        homologyMap ((NatTrans.mapHomologicalComplex (globalSectionsScalarComparisonNat X f)
          (.up ℤ)).app K) n =
      ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
        (homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
          (complexUnit X f K)) n ≫
          homologyMap ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
            (.up ℤ)).app ((extendComplex X f).obj K)).hom n ≫
          (mappedCohomologyIso (ModuleCat.restrictScalars f)
            (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
              ((extendComplex X f).obj K)) n).hom) := by
  letI := extendScalars_preservesHomology f hf
  let P : BoundedCochain (ModuleCat R) :=
    ⟨((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj K, ⟨d, inferInstance⟩⟩
  letI : ((extendComplex X f).obj K).IsStrictlyGE d := by
    change CochainComplex.IsStrictlyGE (((extend X f).mapHomologicalComplex (.up ℤ)).obj K) d
    infer_instance
  let Q : BoundedCochain (ModuleCat S) :=
    ⟨((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
      ((extendComplex X f).obj K), ⟨d, inferInstance⟩⟩
  let k : P ⟶ (restrictBoundedCochain f).obj Q := by
    change P.complex ⟶ ((restrictBoundedCochain f).obj Q).complex
    exact
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map (complexUnit X f K) ≫
      ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
        (.up ℤ)).app ((extendComplex X f).obj K)).hom
  have hm : ((NatTrans.mapHomologicalComplex (globalSectionsScalarComparisonNat X f)
      (.up ℤ)).app K) = (extendBoundedCochain f).map k ≫ coefficientCounit f Q := by
    apply HomologicalComplex.hom_ext
    intro i
    change (globalSectionsScalarComparisonNat X f).app (K.X i) =
      (ModuleCat.extendScalars f).map (k.f i) ≫
        ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm (𝟙 ((ModuleCat.restrictScalars f).obj (Q.complex.X i)))
    have hk : ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _)
        ((globalSectionsScalarComparisonNat X f).app (K.X i)) = k.f i :=
      globalSectionsScalarComparison_complex_unit X f K i
    calc
      _ = ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm (k.f i) :=
        ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).eq_symm_apply.mpr hk
      _ = (ModuleCat.extendScalars f).map (k.f i) ≫
          (ModuleCat.extendRestrictScalarsAdj f).counit.app (Q.complex.X i) :=
        (ModuleCat.extendRestrictScalarsAdj f).homEquiv_counit _ _ (k.f i)
      _ = _ := congrArg (fun t => (ModuleCat.extendScalars f).map (k.f i) ≫ t)
        ((ModuleCat.extendRestrictScalarsAdj f).homEquiv_symm_id (Q.complex.X i)).symm
  have h := scalarAdjointChainMap_cohomology f hf P Q k n
  have hc := congrArg (fun t =>
    (mappedCohomologyIso (ModuleCat.extendScalars f) P.complex n).inv ≫ homologyMap t n) hm
  have hr := congrArg (fun t =>
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
      (t ≫ (mappedCohomologyIso (ModuleCat.restrictScalars f) Q.complex n).hom))
    (homologyMap_comp
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map (complexUnit X f K))
      ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
        (.up ℤ)).app ((extendComplex X f).obj K)).hom n)
  convert (hc.trans h).trans hr using 1; rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients








