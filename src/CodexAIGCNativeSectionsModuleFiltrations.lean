import CodexAIGCModuleSubcomplexFiltrationRealization
import CodexAIGCExactFunctorComplexSubobjects
import CodexAIGCNativeModuleDerivedGlobalSections
import CodexAIGCNativeSheafFilteredComplexData
import CodexAIGCNativeWeightedComparison

/-! Actual global sections of bounded sheaf filtrations are represented by
the ranges of their true inclusion arrows. Only zero objects and isomorphisms
are transported here; global sections are not assumed exact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open ExactFunctorFiltrations NativeModuleSheaves ModuleSubcomplexFiltrations
variable {K : Type} [Field K] {X : TopCat}

def moduleSectionsComplexFunctor :
    Complex K X ⥤ CochainComplex (ModuleCat K) ℤ :=
  (nativeGlobalSections K X).mapHomologicalComplex (.up ℤ)

local instance : (nativeGlobalSections K X).PreservesMonomorphisms := by
  infer_instance
local instance : (moduleSectionsComplexFunctor (K := K) (X := X)).PreservesMonomorphisms := by
  dsimp only [moduleSectionsComplexFunctor]
  infer_instance

lemma moduleSectionsComplex_isStrictlyGE (C : Complex K X) (N : ℤ)
    [C.IsStrictlyGE N] :
    CochainComplex.IsStrictlyGE
      ((moduleSectionsComplexFunctor (K := K) (X := X)).obj C) N := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  change IsZero ((nativeGlobalSections K X).obj (C.X i))
  exact (nativeGlobalSections K X).map_isZero
    (CochainComplex.isZero_of_isStrictlyGE C N i hi)

def Increasing.moduleSectionsSteps {C : Complex K X} (W : Increasing K X C)
    (a : ℤ) : Subobject ((moduleSectionsComplexFunctor (K := K) (X := X)).obj C) :=
  mappedSubobject moduleSectionsComplexFunctor (W.step a)

lemma Increasing.moduleSectionsSteps_bounded {C : Complex K X}
    (W : Increasing K X C) (i : ℤ) :
    ∃ a b : ℤ,
      IsZero ((W.moduleSectionsSteps a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((W.moduleSectionsSteps b).arrow.f i) := by
  obtain ⟨a,ha⟩ := W.degree_lower i
  obtain ⟨b,hb⟩ := W.degree_upper i
  letI := hb
  exact ⟨a,b,mappedSubcomplexTerm_isZero (nativeGlobalSections K X)
    (.up ℤ) (W.step a) i ha,
    mappedSubcomplexArrow_isIso (nativeGlobalSections K X) (.up ℤ) (W.step b) i⟩

def Decreasing.moduleSectionsSteps {C : Complex K X} (F : Decreasing K X C)
    (p : ℤ) : Subobject ((moduleSectionsComplexFunctor (K := K) (X := X)).obj C) :=
  mappedSubobject moduleSectionsComplexFunctor (F.step p)

lemma Decreasing.moduleSectionsSteps_bounded {C : Complex K X}
    (F : Decreasing K X C) (i : ℤ) :
    ∃ a b : ℤ,
      IsIso ((F.moduleSectionsSteps a).arrow.f i) ∧
      IsZero ((F.moduleSectionsSteps b : CochainComplex (ModuleCat K) ℤ).X i) := by
  obtain ⟨a,ha⟩ := F.degree_lower i
  obtain ⟨b,hb⟩ := F.degree_upper i
  letI := ha
  exact ⟨a,b,mappedSubcomplexArrow_isIso (nativeGlobalSections K X)
    (.up ℤ) (F.step a) i,
    mappedSubcomplexTerm_isZero (nativeGlobalSections K X) (.up ℤ) (F.step b) i hb⟩

def BoundedFiltered.moduleSectionsWeighted (C : BoundedFiltered K X) :
    BoundedWeightedCochain K where
  weighted := weighted C.weight.moduleSectionsSteps
    ((mappedSubobject_monotone moduleSectionsComplexFunctor).comp C.weight.monotone)
    C.weight.moduleSectionsSteps_bounded
  boundedBelow := by
    obtain ⟨N,hN⟩ := C.boundedBelow
    letI := hN
    exact ⟨N,moduleSectionsComplex_isStrictlyGE C.complex N⟩

def BoundedBifiltered.moduleSectionsBifiltered (C : BoundedBifiltered K X) :
    BifilteredCochainComplex K :=
  bifiltered C.weight.moduleSectionsSteps C.hodge.moduleSectionsSteps
    ((mappedSubobject_monotone moduleSectionsComplexFunctor).comp C.weight.monotone)
    (fun _ _ h => mappedSubobject_monotone moduleSectionsComplexFunctor (C.hodge.antitone h))
    C.weight.moduleSectionsSteps_bounded C.hodge.moduleSectionsSteps_bounded

lemma BoundedBifiltered.moduleSectionsBifiltered_isStrictlyGE
    (C : BoundedBifiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    C.moduleSectionsBifiltered.complex.IsStrictlyGE N :=
  moduleSectionsComplex_isStrictlyGE C.complex N

def BoundedBifiltered.moduleSectionsNativeBifiltered
    (C : BoundedBifiltered ℂ X) : BoundedNativeBifilteredCochain where
  bifiltered := C.moduleSectionsBifiltered
  boundedBelow := by
    obtain ⟨N,hN⟩ := C.boundedBelow
    letI := hN
    exact ⟨N,C.moduleSectionsBifiltered_isStrictlyGE N⟩

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
