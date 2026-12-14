import CodexAIGCNativeFiniteFreeHypercohomologyScalar
import CodexAIGCNativeAcyclicRestrictionComputationSquare
import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality
import CodexAIGCNativeChosenInjectiveAcyclicComputation
import CodexAIGCNativeAcyclicHypercohomologyNaturality

/-! Actual: the old unit comparison, followed by the genuine extended
acyclic-resolution computation, is the canonical raw unit on the chosen
injective complex. All squares are derived from actual naturality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι] (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
local instance : (ModuleCat.restrictScalars.{0,0,0} f).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars f)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars f) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars f) from ⟨inferInstance, inferInstance⟩)

def finiteFreeComplexUnit (C : CochainComplex.Plus (ModuleSheaf R X)) :
    C ⟶ restrictPlus X f ((extendPlusFunctor X f).obj C) :=
  ObjectProperty.homMk (complexUnit X f C.obj)

include b

lemma finiteFreeRestrictedExtendedInjectiveTerm_acyclic
    (C : CochainComplex.Plus (ModuleSheaf R X)) (i : ℤ) :
    NativeGlobalSectionsAcyclic R X
      ((restrictPlus X f ((extendPlusFunctor X f).obj (finiteFreeInjectivePlus X C))).obj.X i) := by
  intro n
  letI := restrictedExtension_injective X f b ((nativePlusInjectiveComplex R X C).X i)
  exact nativeHigherGlobalSections_injective R X
    ((restrict X f).obj ((extend X f).obj ((nativePlusInjectiveComplex R X C).X i))) n

lemma finiteFreeComplexUnit_replacement_square (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (hypercohomologyComparisonFunctor X R n).map (finiteFreeComplexUnit X f C) ≫
        (flatRestrictHypercohomologyIso X f hf ((extendPlusFunctor X f).obj C) n).hom ≫
        (ModuleCat.restrictScalars f).map (finiteFreeExtendedComplexComputedIso X f b C n).hom =
      (nativeHypercohomologyComputedIso R X C n).hom ≫
        homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
          (complexUnit X f (nativePlusInjectiveComplex R X C))) n ≫
        homologyMap ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
          (.up ℤ)).app ((extendComplex X f).obj (nativePlusInjectiveComplex R X C))).hom n ≫
        (mappedCohomologyIso (ModuleCat.restrictScalars f)
          (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
            ((extendComplex X f).obj (nativePlusInjectiveComplex R X C))) n).hom := by
  let H := hypercohomologyComparisonFunctor X R n
  let HS := hypercohomologyComparisonFunctor X S n
  let U := ModuleCat.restrictScalars f
  let I := finiteFreeInjectivePlus X C
  let E := (extendPlusFunctor X f).obj I
  let a := finiteFreeInjectivePlusArrow X C
  let ea := (extendPlusFunctor X f).map a
  let hc := finiteFreeExtendedInjectivePlusTerm_acyclic X f b C
  let hr := finiteFreeRestrictedExtendedInjectiveTerm_acyclic X f b C
  let hi := nativeChosenInjectivePlusTerm_acyclic R X C
  have hu : finiteFreeComplexUnit X f C ≫ restrictPlusMap X f ea =
      a ≫ finiteFreeComplexUnit X f I := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro j
    convert (unit_naturality X f (a.hom.f j)).symm using 1 <;> rfl
  have hn := flatRestrictHypercohomologyIso_naturality X f hf ea n
  have hb := flatRestrictHypercohomologyIso_acyclic_square X f hf E hc hr n
  have hp := nativeAcyclicHypercohomologyComputedIso_naturality R X
    (finiteFreeComplexUnit X f I) hi hr n
  have ha := nativeChosenInjectivePlusArrow_computed_square R X C n
  have he : (finiteFreeExtendedComplexComputedIso X f b C n).hom =
      HS.map ea ≫ (nativeAcyclicHypercohomologyComputedIso S X E hc n).hom := by
    simp only [finiteFreeExtendedComplexComputedIso, Iso.trans_hom, Functor.mapIso_hom]
    rfl
  have p₁ := congrArg (fun t => H.map (finiteFreeComplexUnit X f C) ≫
      (flatRestrictHypercohomologyIso X f hf ((extendPlusFunctor X f).obj C) n).hom ≫ U.map t) he
  have p₂ := congrArg (fun t => H.map (finiteFreeComplexUnit X f C) ≫ t ≫
      U.map (nativeAcyclicHypercohomologyComputedIso S X E hc n).hom) hn.symm
  have p₃ := congrArg (fun t => t ≫ (flatRestrictHypercohomologyIso X f hf E n).hom ≫
      U.map (nativeAcyclicHypercohomologyComputedIso S X E hc n).hom)
    (congrArg H.map hu)
  have p₄ := congrArg (fun t => H.map a ≫ H.map (finiteFreeComplexUnit X f I) ≫ t) hb
  have p₅ := congrArg (fun t => H.map a ≫ t ≫
      homologyMap ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
        (.up ℤ)).app E.obj).hom n ≫
      (mappedCohomologyIso U (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj E.obj) n).hom) hp
  have p₆ := congrArg (fun t => t ≫
      homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (complexUnit X f (nativePlusInjectiveComplex R X C))) n ≫
      homologyMap ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
        (.up ℤ)).app E.obj).hom n ≫
      (mappedCohomologyIso U (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj E.obj) n).hom) ha
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at p₁ p₂ p₃ p₄ p₅ p₆
  convert (((((p₁.trans p₂).trans p₃).trans p₄).trans p₅).trans p₆) using 1; rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients



