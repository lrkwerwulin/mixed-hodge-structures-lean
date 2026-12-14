import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCNativeSheafWeightedRestrictionDictionary
import CodexAIGCCanonicalFunctorFiltration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.CanonicalCoefficientFiltration
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafCoefficients MixedHodge.NativeSheafFilteredComplexData

theorem condition {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex.Plus (ModuleSheaf R T)) (m : ℤ) :
    SubcomplexOfDegreeSubobjects.CanonicalCondition C.obj m ((canonicalFiltered C).weight.step m) := by
  have heq : (canonicalFiltered C).weight.step m = canonicalSubcomplex C.obj m :=
    Classical.choose_spec (exists_canonicalWeight C.obj) m
  exact heq.symm ▸ Classical.choose_spec (exists_canonicalSubcomplex C.obj m)

theorem exists_map {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (C : CochainComplex.Plus (ModuleSheaf R T)) (E : CochainComplex.Plus (ModuleSheaf S T))
    (f : R →+* S) (u : C.obj ⟶ (restrictComplex T f).obj E.obj) :
    ∃! w : WeightedMap (canonicalFiltered C) ((canonicalFiltered E).restrictCoefficients f),
      w.chainMap = u := by
  let F := restrict T f
  letI : F.Additive := by dsimp [F]; infer_instance
  letI : F.PreservesHomology := by dsimp [F]; infer_instance
  letI : F.PreservesMonomorphisms := by dsimp [F]; infer_instance
  have hC (m : ℤ) := condition C m
  have hE (m : ℤ) : SubcomplexOfDegreeSubobjects.CanonicalCondition
      ((restrictComplex T f).obj E.obj) m
        (((canonicalFiltered E).restrictCoefficients f).weight.step m) :=
    CanonicalFunctorFiltration.condition F m ((canonicalFiltered E).weight.step m) (condition E m)
  have hlift (m : ℤ) := SubcomplexOfDegreeSubobjects.canonical_lift u m
    ((canonicalFiltered C).weight.step m)
    (((canonicalFiltered E).restrictCoefficients f).weight.step m) (hC m) (hE m)
  let w : WeightedMap (canonicalFiltered C) ((canonicalFiltered E).restrictCoefficients f) :=
    { chainMap := u
      weightMap := fun m => Classical.choose (hlift m)
      comm := fun m => (Classical.choose_spec (hlift m)).1 }
  refine ⟨w,rfl,?_⟩
  intro v hv
  apply WeightedMap.ext
  exact hv

end CodexAIGC.CanonicalCoefficientFiltration
