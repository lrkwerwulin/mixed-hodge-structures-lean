import CodexAIGCNativeGodementSectionsFiltrationRealization
import CodexAIGCNativeSheafHypercohomologyHodgeLowerBound
import CodexAIGCNativeSheafHypercohomologyHodgeUpperBound

/-! A genuine single-F sheaf complex and its Godement filtered Γ model.
Hypercohomology F is the actual image filtration with proved finite bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open NativeModuleSheaves ExactFunctorFiltrations ModuleSubcomplexFiltrations
variable {X : TopCat}

structure SingleFilteredSheafComplex where
  source : CochainComplex.Plus (ModuleSheaf ℂ X)
  hodge : Decreasing ℂ X source.obj

local instance : PreservesFiniteLimits (NativeGodement.totalResolutionFunctor ℂ X) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance : (NativeGodement.totalResolutionFunctor ℂ X).PreservesMonomorphisms := by
  infer_instance
local instance : (moduleSectionsComplexFunctor (K := ℂ) (X := X)).PreservesMonomorphisms := by
  dsimp only [moduleSectionsComplexFunctor]
  infer_instance

def SingleFilteredSheafComplex.godementNativeWithBound
    (C : SingleFilteredSheafComplex (X := X)) (N : ℤ) [C.source.obj.IsStrictlyGE N] :
    NativeFilteredCochain ℂ := by
  letI := NativeGodement.totalResolution_isStrictlyGE ℂ X C.source.obj N
  let F := (C.hodge.mapTotal N).moduleSectionsSteps
  let hF : Antitone F := fun _ _ h =>
    mappedSubobject_monotone (moduleSectionsComplexFunctor (K := ℂ) (X := X))
      ((C.hodge.mapTotal N).antitone h)
  exact {
    complex := moduleSectionsComplexFunctor.obj ((NativeGodement.totalResolutionFunctor ℂ X).obj C.source.obj)
    boundedBelow := ⟨N, moduleSectionsComplex_isStrictlyGE _ N⟩
    filtration := decreasing F hF (C.hodge.mapTotal N).moduleSectionsSteps_bounded
    filtration_preserves := fun i j p => termRange_differential (F p) i j }

def SingleFilteredSheafComplex.godementNative
    (C : SingleFilteredSheafComplex (X := X)) : NativeFilteredCochain ℂ := by
  let N := Classical.choose C.source.property
  letI := Classical.choose_spec C.source.property
  exact C.godementNativeWithBound N

def SingleFilteredSheafComplex.hypercohomologyHodge
    (C : SingleFilteredSheafComplex (X := X)) (n : ℤ) :
    DecreasingFiltration ℂ ((nativeHypercohomologyFunctor ℂ X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X)).Q.obj C.source)) where
  step p := hypercohomologyHodgeStep C.source C.hodge n p
  antitone := hypercohomologyHodgeStep_antitone C.source C.hodge n
  bounded := by
    obtain ⟨a,ha⟩ := hypercohomologyHodgeStep_eventually_eq_top C.source C.hodge n
    obtain ⟨b,hb⟩ := hypercohomologyHodgeStep_eventually_eq_bot C.source C.hodge n
    exact ⟨a,b,ha a le_rfl,hb b le_rfl⟩

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData