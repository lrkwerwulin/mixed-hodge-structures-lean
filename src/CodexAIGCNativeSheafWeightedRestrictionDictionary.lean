import CodexAIGCNativeFlatHypercohomologyRestriction
import CodexAIGCNativeSheafBoundedSubquotients
import CodexAIGCExactFunctorSubquotientIso
import CodexAIGCExactFunctorComplexSubobjects

/-! Prepared, unverified: actual coefficient restriction of weighted
sheaf complexes and the true cokernel comparison on their grades. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open NativeModuleSheaves NativeSheafCoefficients ExactFunctorFiltrations
variable {R S : Type} [CommRing R] [CommRing S] {X : TopCat} (f : R →+* S)
local instance : (restrictComplex X f).Additive := by
  dsimp only [restrictComplex]
  infer_instance
local instance : (restrictComplex X f).PreservesHomology := by
  dsimp only [restrictComplex]
  infer_instance
local instance : PreservesFiniteLimits (restrictComplex X f) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance : (restrictComplex X f).PreservesMonomorphisms := by infer_instance

def Increasing.restrictCoefficients {C : Complex S X} (W : Increasing S X C) :
    Increasing R X ((restrictComplex X f).obj C) where
  step a := mappedSubobject (restrictComplex X f) (W.step a)
  monotone := (mappedSubobject_monotone _).comp W.monotone
  degree_lower i := by
    obtain ⟨a,ha⟩ := W.degree_lower i
    exact ⟨a, mappedSubcomplexTerm_isZero (restrict X f) (.up ℤ) (W.step a) i ha⟩
  degree_upper i := by
    obtain ⟨a,ha⟩ := W.degree_upper i
    letI := ha
    exact ⟨a, mappedSubcomplexArrow_isIso (restrict X f) (.up ℤ) (W.step a) i⟩

def BoundedFiltered.restrictCoefficients (C : BoundedFiltered S X) : BoundedFiltered R X where
  complex := (restrictComplex X f).obj C.complex
  boundedBelow := (restrictPlus X f ⟨C.complex,C.boundedBelow⟩).property
  weight := C.weight.restrictCoefficients f

def BoundedFiltered.restrictCoefficientsGradedIso (C : BoundedFiltered S X) (a : ℤ) :
    (C.restrictCoefficients f).weight.graded a ≅ (restrictComplex X f).obj (C.weight.graded a) :=
  mappedSubquotientIso (restrictComplex X f) (C.weight.step (a-1)) (C.weight.step a)
    (C.weight.monotone (by omega))

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData