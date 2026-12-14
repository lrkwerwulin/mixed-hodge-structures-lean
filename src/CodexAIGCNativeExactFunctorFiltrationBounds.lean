import CodexAIGCExactFunctorComplexSubobjects
import CodexAIGCNativeSheafFilteredComplexData

/-! Prepared and unverified: an actual exact endofunctor of native module
sheaves maps native increasing and decreasing filtrations, including their
degree-dependent finite bounds. No uniform bound on all degrees is imposed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open ExactFunctorFiltrations
variable {R : Type} [CommRing R] {X : TopCat}
  (F : NativeModuleSheaves.ModuleSheaf R X ⥤ NativeModuleSheaves.ModuleSheaf R X)
  [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]

def Increasing.mapExact {K : Complex R X} (W : Increasing R X K) :
    Increasing R X ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) where
  step a := mappedSubobject (F.mapHomologicalComplex (ComplexShape.up ℤ)) (W.step a)
  monotone := (mappedSubobject_monotone _).comp W.monotone
  degree_lower n := by
    obtain ⟨a, ha⟩ := W.degree_lower n
    exact ⟨a, mappedSubcomplexTerm_isZero F _ (W.step a) n ha⟩
  degree_upper n := by
    obtain ⟨a, ha⟩ := W.degree_upper n
    letI := ha
    exact ⟨a, mappedSubcomplexArrow_isIso F _ (W.step a) n⟩

def Decreasing.mapExact {K : Complex R X} (H : Decreasing R X K) :
    Decreasing R X ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) where
  step a := mappedSubobject (F.mapHomologicalComplex (ComplexShape.up ℤ)) (H.step a)
  antitone a b hab := mappedSubobject_monotone _ (H.antitone hab)
  degree_lower n := by
    obtain ⟨a, ha⟩ := H.degree_lower n
    letI := ha
    exact ⟨a, mappedSubcomplexArrow_isIso F _ (H.step a) n⟩
  degree_upper n := by
    obtain ⟨a, ha⟩ := H.degree_upper n
    exact ⟨a, mappedSubcomplexTerm_isZero F _ (H.step a) n ha⟩

def Increasing.mapExactGradedIso {K : Complex R X} (W : Increasing R X K) (a : ℤ) :
    (W.mapExact F).graded a ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (W.graded a) :=
  mappedSubquotientIso (F.mapHomologicalComplex (ComplexShape.up ℤ))
    (W.step (a-1)) (W.step a) (W.monotone (by omega))

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
