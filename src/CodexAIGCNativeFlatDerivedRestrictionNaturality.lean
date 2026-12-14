import CodexAIGCNativeFlatComplexDerivedRestriction
import CodexAIGCNativeDerivedReplacementHomotopyNaturality
import CodexAIGCNativeComplexDerivedComputedNaturality

/-! Prepared, unverified: the actual flat restriction comparison is natural
on bounded-below sheaf complexes. The replacement square is derived from
the chosen chain representative's genuine homotopy, not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictPlusMap {C D : CochainComplex.Plus (ModuleSheaf S X)} (g : C ⟶ D) :
    restrictPlus X f C ⟶ restrictPlus X f D :=
  ObjectProperty.homMk ((restrictComplex X f).map g.hom)

lemma flatRestrictComplexDerivedGlobalSectionsIso_naturality (hf : f.Flat)
    {C D : CochainComplex.Plus (ModuleSheaf S X)} (g : C ⟶ D) :
    (nativeComplexDerivedGlobalSections R X).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map (restrictPlusMap X f g)) ≫
      (flatRestrictComplexDerivedGlobalSectionsIso X f hf D).hom =
    (flatRestrictComplexDerivedGlobalSectionsIso X f hf C).hom ≫
      ((ModuleCat.restrictScalars f).mapHomotopyCategory (.up ℤ)).map
        ((nativeComplexDerivedGlobalSections S X).map
          ((CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.map g)) := by
  let T := restrict X f
  let U := ModuleCat.restrictScalars f
  let IC := nativePlusInjectiveComplex S X C
  let ID := nativePlusInjectiveComplex S X D
  let JC := (T.mapHomologicalComplex (.up ℤ)).obj IC
  let JD := (T.mapHomologicalComplex (.up ℤ)).obj ID
  letI : T.PreservesInjectiveObjects := nativeFlatRestriction_preservesInjectiveObjects X f hf
  letI : CochainComplex.IsStrictlyGE JC (nativePlusLowerBound S X C - 1) := inferInstance
  letI : CochainComplex.IsStrictlyGE JD (nativePlusLowerBound S X D - 1) := inferInstance
  letI (j : ℤ) : Injective (JC.X j) := by
    change Injective (T.obj (IC.X j))
    infer_instance
  letI (j : ℤ) : Injective (JD.X j) := by
    change Injective (T.obj (ID.X j))
    infer_instance
  letI : CochainComplex.IsKInjective JC :=
    CochainComplex.isKInjective_of_injective JC (nativePlusLowerBound S X C - 1)
  letI : CochainComplex.IsKInjective JD :=
    CochainComplex.isKInjective_of_injective JD (nativePlusLowerBound S X D - 1)
  let uC := (T.mapHomologicalComplex (.up ℤ)).map
    (nativeComplexInjectiveReplacementι S X C.obj (nativePlusLowerBound S X C))
  let uD := (T.mapHomologicalComplex (.up ℤ)).map
    (nativeComplexInjectiveReplacementι S X D.obj (nativePlusLowerBound S X D))
  letI : QuasiIso uC := by dsimp only [uC]; infer_instance
  letI : QuasiIso uD := by dsimp only [uD]; infer_instance
  let r := nativeReplacementChainMap S X g
  let h := (T.mapHomologicalComplex (.up ℤ)).map r
  have hs : Homotopy ((restrictPlusMap X f g).hom ≫ uD) (uC ≫ h) := by
    convert T.mapHomotopy (nativeReplacementChainMap_homotopy S X g) using 1
    all_goals try simp only [Functor.map_comp]
    all_goals rfl
  have hA := nativeComplexDerivedGlobalSectionsAnyReplacementIso_homotopy_naturality
    R X (restrictPlusMap X f g) JC JD uC uD h hs
  let AC := nativeComplexDerivedGlobalSectionsAnyReplacementIso R X (restrictPlus X f C) JC uC
  let AD := nativeComplexDerivedGlobalSectionsAnyReplacementIso R X (restrictPlus X f D) JD uD
  let EC := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).app IC
  let ED := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).app ID
  let G := (nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)
  let Q := HomotopyCategory.quotient (ModuleCat R) (.up ℤ)
  let B := U.mapHomotopyCategory (.up ℤ)
  let FC := (U.mapHomotopyCategoryFactors (.up ℤ)).app (G.obj IC)
  let FD := (U.mapHomotopyCategoryFactors (.up ℤ)).app (G.obj ID)
  have hB := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).hom.naturality r
  have hC := (U.mapHomotopyCategoryFactors (.up ℤ)).inv.naturality (G.map r)
  have hn := nativeComplexDerivedGlobalSectionsComputedIso_naturality S X g
  have hD : (HomotopyCategory.quotient (ModuleCat S) (.up ℤ)).map (G.map r) ≫
      (nativeComplexDerivedGlobalSectionsComputedIso S X D).inv =
      (nativeComplexDerivedGlobalSectionsComputedIso S X C).inv ≫
        (nativeComplexDerivedGlobalSections S X).map
          ((CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.map g) := by
    apply (cancel_mono (nativeComplexDerivedGlobalSectionsComputedIso S X D).hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using congrArg
      (fun t => (nativeComplexDerivedGlobalSectionsComputedIso S X C).inv ≫ t) hn.symm
  have hDb := congrArg B.map hD
  simp only [Functor.map_comp] at hDb
  have hBq := congrArg Q.map hB
  simp only [Functor.map_comp] at hBq
  simp only [Functor.comp_map] at hC
  simp only [flatRestrictComplexDerivedGlobalSectionsIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  change (nativeComplexDerivedGlobalSections R X).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map (restrictPlusMap X f g)) ≫
      AD.hom ≫ Q.map ED.hom ≫ FD.inv ≫
      B.map (nativeComplexDerivedGlobalSectionsComputedIso S X D).inv =
    AC.hom ≫ Q.map EC.hom ≫ FC.inv ≫
      B.map (nativeComplexDerivedGlobalSectionsComputedIso S X C).inv ≫
      B.map ((nativeComplexDerivedGlobalSections S X).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.map g))
  calc
    _ = AC.hom ≫ Q.map (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map h) ≫
        Q.map ED.hom ≫ FD.inv ≫ B.map (nativeComplexDerivedGlobalSectionsComputedIso S X D).inv := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ Q.map ED.hom ≫ FD.inv ≫
          B.map (nativeComplexDerivedGlobalSectionsComputedIso S X D).inv) hA
    _ = AC.hom ≫ Q.map EC.hom ≫ Q.map ((U.mapHomologicalComplex (.up ℤ)).map (G.map r)) ≫
        FD.inv ≫ B.map (nativeComplexDerivedGlobalSectionsComputedIso S X D).inv := by
      convert congrArg
        (fun t => AC.hom ≫ t ≫ FD.inv ≫
          B.map (nativeComplexDerivedGlobalSectionsComputedIso S X D).inv) hBq using 1
      all_goals try simp only [Category.assoc]
      all_goals rfl
    _ = AC.hom ≫ Q.map EC.hom ≫ FC.inv ≫
        B.map ((HomotopyCategory.quotient (ModuleCat S) (.up ℤ)).map (G.map r)) ≫
        B.map (nativeComplexDerivedGlobalSectionsComputedIso S X D).inv := by
      convert congrArg
        (fun t => AC.hom ≫ Q.map EC.hom ≫ t ≫
          B.map (nativeComplexDerivedGlobalSectionsComputedIso S X D).inv) hC using 1
      all_goals try simp only [Category.assoc]
      all_goals rfl
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => AC.hom ≫ Q.map EC.hom ≫ FC.inv ≫ t) hDb

end CodexAIGC.MixedHodge.NativeSheafCoefficients
