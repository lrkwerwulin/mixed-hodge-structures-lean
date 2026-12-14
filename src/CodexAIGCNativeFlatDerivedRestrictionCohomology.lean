import CodexAIGCNativeFlatDerivedRestrictionNaturality
import CodexAIGCHomotopyMappedCohomology

/-! Prepared, unverified: applying actual Hn to the whole restriction
comparison gives the already constructed canonical hypercohomology
restriction comparison. No chosen Hn identification is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

local instance : (ModuleCat.restrictScalars f).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars f)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars f) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars f) from
      ⟨inferInstance, inferInstance⟩)

lemma flatRestrictComplexDerivedGlobalSectionsIso_cohomology (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    (HomotopyCategory.homologyFunctor (ModuleCat R) (.up ℤ) n).mapIso
        (flatRestrictComplexDerivedGlobalSectionsIso X f hf C) ≪≫
      (homotopyMappedCohomologyNatIso (ModuleCat.restrictScalars f) (.up ℤ) n).app
        ((nativeComplexDerivedGlobalSections S X).obj
          ((CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.obj C)) =
    flatRestrictHypercohomologyIso X f hf C n := by
  let T := restrict X f
  let U := ModuleCat.restrictScalars f
  letI : U.PreservesHomology :=
    ((Functor.exact_tfae U).out 3 2).mp
      (show PreservesFiniteLimits U ∧ PreservesFiniteColimits U from
        ⟨inferInstance, inferInstance⟩)
  let I := nativePlusInjectiveComplex S X C
  let J := (T.mapHomologicalComplex (.up ℤ)).obj I
  letI : T.PreservesInjectiveObjects := nativeFlatRestriction_preservesInjectiveObjects X f hf
  letI : CochainComplex.IsStrictlyGE J (nativePlusLowerBound S X C - 1) := inferInstance
  letI (j : ℤ) : Injective (J.X j) := by
    change Injective (T.obj (I.X j))
    infer_instance
  letI : CochainComplex.IsKInjective J :=
    CochainComplex.isKInjective_of_injective J (nativePlusLowerBound S X C - 1)
  let u := (T.mapHomologicalComplex (.up ℤ)).map
    (nativeComplexInjectiveReplacementι S X C.obj (nativePlusLowerBound S X C))
  letI : QuasiIso u := by dsimp only [u]; infer_instance
  let GSI := ((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj I
  let e := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).app I
  let HR := HomotopyCategory.homologyFunctor (ModuleCat R) (.up ℤ) n
  let HS := HomotopyCategory.homologyFunctor (ModuleCat S) (.up ℤ) n
  let A := nativeComplexDerivedGlobalSectionsAnyReplacementIso R X (restrictPlus X f C) J u
  let B := nativeComplexDerivedGlobalSectionsComputedIso S X C
  let Z := homotopyMappedCohomologyNatIso U (.up ℤ) n
  have hn := Z.hom.naturality B.inv
  have hc := homotopyMappedCohomologyNatIso_quotient U (.up ℤ) GSI n
  have he := (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (.up ℤ) n).hom.naturality e.hom
  apply Iso.ext
  simp only [Functor.comp_map] at hn
  simp only [flatRestrictComplexDerivedGlobalSectionsIso, flatRestrictHypercohomologyIso,
    nativeHypercohomologyAnyReplacementIso, nativeHypercohomologyComputedIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp]
  have hnc := congrArg
    (fun t => HR.map A.hom ≫ HR.map
      ((HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).map e.hom) ≫
      HR.map ((U.mapHomotopyCategoryFactors (.up ℤ)).app GSI).inv ≫ t) hn
  have hcHom := congrArg Iso.hom hc
  change Z.hom.app ((HomotopyCategory.quotient (ModuleCat S) (.up ℤ)).obj
    (nativeComplexGlobalSectionsRepresentative S X C.obj (nativePlusLowerBound S X C))) = _ at hcHom
  rw [hcHom] at hnc
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc] at hnc
  simp only [Functor.comp_map] at he
  have hec := congrArg
    (fun t => HR.map A.hom ≫ t ≫ (mappedCohomologyIso U GSI n).hom ≫
      U.map ((HomotopyCategory.homologyFunctorFactors (ModuleCat S) (.up ℤ) n).app GSI).inv ≫
      U.map (HS.map B.inv)) he
  dsimp only [HR, HS] at hnc hec
  simp only [Functor.map_inv_hom'_assoc] at hnc
  simp only [Category.assoc] at hec
  convert hnc.trans hec using 1
  all_goals try simp only [Category.assoc, Functor.map_comp, Iso.trans_inv,
    Functor.mapIso_inv]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients
