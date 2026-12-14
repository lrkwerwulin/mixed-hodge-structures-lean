import CodexAIGCNativeRestrictionGodementTotal
import CodexAIGCNativeGodementTotalExactFunctor
import CodexAIGCExactFunctorSubobjectMap
import CodexAIGCNativeFiniteFreeRestrictionInjectives

/-! Actual: selected subcomplexes transport along the genuine
natural restriction/Godement total comparison, with their actual arrows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
open ExactFunctorFiltrations
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

local instance restrictionGodementTotalPreservesMonos
    {A : Type} [CommRing A] :
    (totalResolutionFunctor A X).PreservesMonomorphisms :=
  CategoryTheory.Functor.preservesMonomorphisms_of_map_exact _
    (((totalResolutionFunctor A X).exact_tfae.out 2 1).mp
      (inferInstance : (totalResolutionFunctor A X).PreservesHomology))

local instance restrictionComplexPreservesMonos :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms :=
  CategoryTheory.Functor.preservesMonomorphisms_of_map_exact _
    ((((restrict X f).mapHomologicalComplex (.up ℤ)).exact_tfae.out 2 1).mp
      (inferInstance : ((restrict X f).mapHomologicalComplex (.up ℤ)).PreservesHomology))

local instance restrictionTotalSubobjectArrowMono
    (K : CochainComplex (ModuleSheaf S X) ℤ) (P : Subobject K) :
    Mono ((totalResolutionFunctor S X).map P.arrow) := by
  letI : (totalResolutionFunctor S X).PreservesMonomorphisms :=
    restrictionGodementTotalPreservesMonos X
  exact CategoryTheory.Functor.map_mono (totalResolutionFunctor S X) P.arrow

local instance restrictionMappedTotalSubobjectArrowMono
    (K : CochainComplex (ModuleSheaf S X) ℤ) (P : Subobject K) :
    Mono (((restrict X f).mapHomologicalComplex (.up ℤ)).map
      ((totalResolutionFunctor S X).map P.arrow)) := by
  letI : Mono ((totalResolutionFunctor S X).map P.arrow) :=
    restrictionTotalSubobjectArrowMono X K P
  letI : ((restrict X f).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms :=
    restrictionComplexPreservesMonos X f
  exact CategoryTheory.Functor.map_mono _ _

local instance restrictionTargetTotalSubobjectArrowMono
    (K : CochainComplex (ModuleSheaf S X) ℤ) (P : Subobject K) :
    Mono ((totalResolutionFunctor R X).map
      (((restrict X f).mapHomologicalComplex (.up ℤ)).map P.arrow)) := by
  letI : ((restrict X f).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms :=
    restrictionComplexPreservesMonos X f
  letI : Mono (((restrict X f).mapHomologicalComplex (.up ℤ)).map P.arrow) :=
    CategoryTheory.Functor.map_mono _ _
  letI : (totalResolutionFunctor R X).PreservesMonomorphisms :=
    restrictionGodementTotalPreservesMonos X
  exact CategoryTheory.Functor.map_mono _ _

lemma restrictGodementTotalIso_subobject_arrow
    (K : CochainComplex (ModuleSheaf S X) ℤ) (P : Subobject K) :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).map
        ((totalResolutionFunctor S X).map P.arrow) ≫
      (restrictGodementTotalIso X f K).hom =
    (restrictGodementTotalIso X f (P : CochainComplex (ModuleSheaf S X) ℤ)).hom ≫
      (totalResolutionFunctor R X).map
        (((restrict X f).mapHomologicalComplex (.up ℤ)).map P.arrow) :=
  restrictGodementTotalIso_naturality X f P.arrow

/-- The actual selected subobject transported to the target total is the
restriction of the original selected source total. The equality follows from
its genuine inclusion square, rather than an assumed weight compatibility. -/
lemma restrictGodementTotalIso_subobject_transport
    (K : CochainComplex (ModuleSheaf S X) ℤ) (P : Subobject K) :
    letI : Mono ((totalResolutionFunctor R X).map
      (((restrict X f).mapHomologicalComplex (.up ℤ)).map P.arrow)) :=
        restrictionTargetTotalSubobjectArrowMono X f K P
    (Subobject.map (C := CochainComplex (ModuleSheaf R X) ℤ) (restrictGodementTotalIso X f K).hom).obj
      (Subobject.mk (C := CochainComplex (ModuleSheaf R X) ℤ)
        (((restrict X f).mapHomologicalComplex (.up ℤ)).map
          ((totalResolutionFunctor S X).map P.arrow))) =
      Subobject.mk (C := CochainComplex (ModuleSheaf R X) ℤ) ((totalResolutionFunctor R X).map
        (((restrict X f).mapHomologicalComplex (.up ℤ)).map P.arrow)) := by
  letI : Mono ((totalResolutionFunctor R X).map
      (((restrict X f).mapHomologicalComplex (.up ℤ)).map P.arrow)) :=
    restrictionTargetTotalSubobjectArrowMono X f K P
  rw [Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _
    (restrictGodementTotalIso X f (P : CochainComplex (ModuleSheaf S X) ℤ))
    (restrictGodementTotalIso_subobject_arrow X f K P).symm
end CodexAIGC.MixedHodge.NativeSheafCoefficients