import CodexAIGCNativeFiniteFreeSectionsTransportNaturality

/-! Actual: the canonical finite-free derived Gamma scalar
comparison is natural in actual sheaf morphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex

private lemma inverse_square {C : Type*} [Category C]
    {A B A' B' : C} (eA : A ≅ A') (eB : B ≅ B')
    (u : A ⟶ B) (v : A' ⟶ B')
    (h : u ≫ eB.hom = eA.hom ≫ v) :
    v ≫ eB.inv = eA.inv ≫ u := by
  have hh := congrArg (fun t => eA.inv ≫ t ≫ eB.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.inv_hom_id_assoc] using hh.symm

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

lemma finiteFreeDerivedGlobalSectionsIso_naturality
    {A B : NativeModuleSheaves.ModuleSheaf R X} (g : A ⟶ B) (n : ℕ) :
    (ModuleCat.extendScalars f).map
        ((NativeModuleSheaves.nativeDerivedGlobalSections R X n).map g) ≫
        (finiteFreeDerivedGlobalSectionsIso X f b B n).hom =
      (finiteFreeDerivedGlobalSectionsIso X f b A n).hom ≫
        (NativeModuleSheaves.nativeDerivedGlobalSections S X n).map ((extend X f).map g) := by
  let T := ModuleCat.extendScalars f
  let GR := NativeModuleSheaves.nativeGlobalSections R X
  let GS := NativeModuleSheaves.nativeGlobalSections S X
  let I := NativeModuleSheaves.nativeInjectiveResolution R X A
  let J := NativeModuleSheaves.nativeInjectiveResolution R X B
  let d := InjectiveResolution.desc g J I
  let H := HomologicalComplex.homologyFunctor (ModuleCat S) (.up ℕ) n
  letI := moduleExtension_preservesSmallLimits f b
  letI : T.Additive := Functor.additive_of_preserves_binary_products T
  letI : T.PreservesHomology :=
    ((Functor.exact_tfae T).out 3 2).mp
      (show PreservesFiniteLimits T ∧ PreservesFiniteColimits T from
        ⟨inferInstance, inferInstance⟩)
  letI := globalSectionsScalarComparisonNat_isIso X f b
  let a (Y : NativeModuleSheaves.ModuleSheaf R X) := T.mapIso
    ((NativeModuleSheaves.nativeInjectiveResolution R X Y).isoRightDerivedObj GR n)
  let c (Y : NativeModuleSheaves.ModuleSheaf R X) :=
    finiteFreeMappedCohomologyIso f b ((GR.mapHomologicalComplex (.up ℕ)).obj
      (NativeModuleSheaves.nativeInjectiveResolution R X Y).cocomplex) n
  let m (Y : NativeModuleSheaves.ModuleSheaf R X) := H.mapIso
    ((NatIso.mapHomologicalComplex (asIso (globalSectionsScalarComparisonNat X f))
      (.up ℕ)).app (NativeModuleSheaves.nativeInjectiveResolution R X Y).cocomplex)
  let z (Y : NativeModuleSheaves.ModuleSheaf R X) :=
    extendedResolutionSectionsNatHomologyIso X f Y n
  let q (Y : NativeModuleSheaves.ModuleSheaf R X) :=
    extendedInjectiveResolutionComputedIso X f b Y n
  have h₁ := congrArg T.map (InjectiveResolution.isoRightDerivedObj_hom_naturality
    g I J d (InjectiveResolution.desc_commutes_zero g J I) GR n)
  simp only [Functor.map_comp, Functor.comp_map] at h₁
  have hc := mappedCohomologyIso_naturality T ((GR.mapHomologicalComplex (.up ℕ)).map d) n
  have h₂ := inverse_square (c A) (c B)
    (HomologicalComplex.homologyMap
      ((T.mapHomologicalComplex (.up ℕ)).map ((GR.mapHomologicalComplex (.up ℕ)).map d)) n)
    (T.map (HomologicalComplex.homologyMap ((GR.mapHomologicalComplex (.up ℕ)).map d) n)) hc
  have h₃ := congrArg H.map
    ((NatTrans.mapHomologicalComplex (globalSectionsScalarComparisonNat X f)
      (.up ℕ)).naturality d)
  simp only [Functor.map_comp] at h₃
  have h₄ := inverse_square (z A) (z B) _ _
    (extendedResolutionSectionsNatHomologyIso_naturality X f g n)
  have h₅ := inverse_square (q A) (q B) _ _
    (extendedInjectiveResolutionComputedIso_naturality X f b g n)
  have p₁ := congrArg (fun t => t ≫ (c B).inv ≫ (m B).hom ≫ (z B).inv ≫ (q B).inv) h₁
  have p₂ := congrArg (fun t => (a A).hom ≫ t ≫ (m B).hom ≫ (z B).inv ≫ (q B).inv) h₂
  have p₃ := congrArg (fun t => (a A).hom ≫ (c A).inv ≫ t ≫ (z B).inv ≫ (q B).inv) h₃
  have p₄ := congrArg (fun t => (a A).hom ≫ (c A).inv ≫ (m A).hom ≫ t ≫ (q B).inv) h₄
  have p₅ := congrArg (fun t => (a A).hom ≫ (c A).inv ≫ (m A).hom ≫ (z A).inv ≫ t) h₅
  simp only [Category.assoc] at p₁ p₂ p₃ p₄ p₅
  convert (((p₁.trans p₂).trans p₃).trans p₄).trans p₅ using 1
  all_goals try simp only [finiteFreeDerivedGlobalSectionsIso, a, c, m, z, q,
    finiteFreeMappedCohomologyIso, extendedResolutionSectionsNatHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients

