import CodexAIGCMixedShiftCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
namespace FilteredRationalCochainComplex
variable {K L : FilteredRationalCochainComplex.{u}}

/-- The actual degreewise-splitting connecting chain map of the cone sequence. -/
def mixedConeConnectingChainMap (f : Map K L) :
    K.mixedShiftOne.complex ⟶ L.mixedShiftOne.complex :=
  CochainComplex.homOfDegreewiseSplit (mixedConeShortComplex f)
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting f.chainMap)

@[simp] theorem mixedConeConnectingChainMap_component (f : Map K L) (n : ℤ) :
    (mixedConeConnectingChainMap f).f n = -f.chainMap.f (n+1) := by
  simp [mixedConeConnectingChainMap,mixedConeShortComplex,CochainComplex.homOfDegreewiseSplit_f,
    CochainComplex.mappingCone.cocycleOfDegreewiseSplit_triangleRotateShortComplexSplitting_v]

/-- The connection of the actual split sequence preserves the shifted W and actual F. -/
def mixedConeConnectingFilteredMap (f : Map K L) : Map K.mixedShiftOne L.mixedShiftOne where
  chainMap := mixedConeConnectingChainMap f
  weight_preserves := by
    intro n m
    rintro x ⟨y,hy,rfl⟩
    change ((mixedConeConnectingChainMap f).f n).hom y ∈ (L.weight (n+1)).step (m-1)
    rw [mixedConeConnectingChainMap_component,ModuleCat.hom_neg,LinearMap.neg_apply]
    exact Submodule.neg_mem _ (f.weight_preserves (n+1) (m-1) ⟨y,hy,rfl⟩)
  hodge_preserves := by
    intro n p
    rintro x ⟨y,hy,rfl⟩
    change (((mixedConeConnectingChainMap f).f n).hom.baseChange ℂ) y ∈ (L.hodge (n+1)).step p
    rw [mixedConeConnectingChainMap_component,ModuleCat.hom_neg,LinearMap.baseChange_neg,
      LinearMap.neg_apply]
    exact Submodule.neg_mem _ (f.hodge_preserves (n+1) p ⟨y,hy,rfl⟩)

end FilteredRationalCochainComplex
namespace NormalizedRationalMixedHodgeComplex
/-- A genuine MHS arrow induced by the actual split-sequence connecting chain map.
Identification with the snake-lemma connecting arrow is a separate theorem. -/
def mixedConeSplitCohomologyConnecting (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    MixedHodgeMorphism (H.mixedShiftOne.cohomologyMixed n) (J.cohomologyMixed (n+1)) :=
  MixedHodgeMorphism.comp (J.mixedShiftCohomologyMorphism n)
    (H.mixedShiftOne.cohomologyMixedMorphism (J := J.mixedShiftOne)
      (FilteredRationalCochainComplex.mixedConeConnectingFilteredMap f) n)
end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge

