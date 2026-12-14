import CodexAIGCNativeAcyclicRestrictionComputationSquare
import CodexAIGCNativeAcyclicHypercohomologyNaturality
import CodexAIGCNativeSheafComparisonHypercohomologyMate

/-! Acyclic complexes compute the actual scalar hypercohomology mate by
taking sections of its source-linear chain map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.RingScalarMateSections

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat.{0}) (f : R →+* S)

private abbrev U := ModuleCat.restrictScalars.{0,0,0} f

local instance : (U f).PreservesHomology :=
  ((Functor.exact_tfae (U f)).out 3 2).mp
    (show PreservesFiniteLimits (U f) ∧ PreservesFiniteColimits (U f)
      from ⟨inferInstance, inferInstance⟩)

private abbrev sections (A : Type) [Ring A] :=
  (nativeGlobalSections A X).mapHomologicalComplex (.up ℤ)

def sourceLinearSectionsMap
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (g : C ⟶ restrictPlus X f D) :
    (sections X R).obj C.obj ⟶ ((U f).mapHomologicalComplex (.up ℤ)).obj ((sections X S).obj D.obj) :=
  (sections X R).map g.hom ≫
    ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).app D.obj).hom

def sourceLinearSectionsMate
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (g : C ⟶ restrictPlus X f D) (n : ℤ) :
    (ModuleCat.extendScalars f).obj (((sections X R).obj C.obj).homology n) ⟶
      ((sections X S).obj D.obj).homology n :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
    (homologyMap (sourceLinearSectionsMap X f g) n ≫
      (mappedCohomologyIso (U f) ((sections X S).obj D.obj) n).hom)

theorem sourceLinearSheafMate_acyclic_square (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (g : C ⟶ restrictPlus X f D)
    (hC : ∀ i, NativeGlobalSectionsAcyclic R X (C.obj.X i))
    (hD : ∀ i, NativeGlobalSectionsAcyclic S X (D.obj.X i))
    (hRD : ∀ i, NativeGlobalSectionsAcyclic R X ((restrictPlus X f D).obj.X i))
    (n : ℤ) :
    (ModuleCat.extendScalars f).map (nativeAcyclicHypercohomologyComputedIso R X C hC n).hom ≫
      sourceLinearSectionsMate X f g n =
    sourceLinearSheafHypercohomologyMate X f hf (.direct g) n ≫
      (nativeAcyclicHypercohomologyComputedIso S X D hD n).hom := by
  let H := hypercohomologyComparisonFunctor X R n
  let a := (nativeAcyclicHypercohomologyComputedIso R X C hC n).hom
  let b := (nativeAcyclicHypercohomologyComputedIso S X D hD n).hom
  let d := (nativeAcyclicHypercohomologyComputedIso R X (restrictPlus X f D) hRD n).hom
  let j := (flatRestrictHypercohomologyIso X f hf D n).hom
  let u := ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).app D.obj).hom
  let k := (mappedCohomologyIso (U f) ((sections X S).obj D.obj) n).hom
  have hnat := nativeAcyclicHypercohomologyComputedIso_naturality R X g hC hRD n
  change H.map g ≫ d = a ≫ homologyMap ((sections X R).map g.hom) n at hnat
  have hflat := flatRestrictHypercohomologyIso_acyclic_square X f hf D hD hRD n
  change j ≫ (U f).map b = d ≫ homologyMap u n ≫ k at hflat
  have h : a ≫ (homologyMap (sourceLinearSectionsMap X f g) n ≫ k) =
      (H.map g ≫ j) ≫ (U f).map b := by
    unfold sourceLinearSectionsMap
    rw [homologyMap_comp]
    change a ≫ ((homologyMap ((sections X R).map g.hom) n ≫ homologyMap u n) ≫ k) =
      (H.map g ≫ j) ≫ (U f).map b
    simp only [Category.assoc]
    rw [hflat, ← Category.assoc (H.map g) d, hnat, Category.assoc]
  unfold sourceLinearSectionsMate sourceLinearSheafHypercohomologyMate
  simp only [Comparison.PseudoMorphism.realize_direct]
  exact (ModuleCat.extendRestrictScalarsAdj f).homEquiv_naturality_right_square
    a (homologyMap (sourceLinearSectionsMap X f g) n ≫ k) (H.map g ≫ j) b h

end CodexAIGC.RingScalarMateSections

#print axioms CodexAIGC.RingScalarMateSections.sourceLinearSheafMate_acyclic_square
