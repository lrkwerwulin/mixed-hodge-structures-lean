import CodexAIGCLogarithmicNegativeWeight
import CodexAIGCLogWeightZeroComplex
import CodexAIGCHolomorphicResolution
import Mathlib.Algebra.Homology.SingleHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogarithmicNonpositiveGradedCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- The actual zeroth weight grade is quasi-isomorphic to the original
constant sheaf complex via the holomorphic de Rham resolution. -/
theorem exists_zero_augmentation : ∃ f : constantComplex ℂ X.space ⟶ (logWeight D).graded 0,
    QuasiIso f := by
  obtain ⟨e, _⟩ := LogWeightZeroComplex.exists_iso D
  let p := (logWeight D).gradedProjection 0
  letI : IsIso p := LogarithmicNegativeWeight.grade_zero_projection_isIso D
  letI : QuasiIso (holomorphicConstantAugmentation X) := HolomorphicResolution.quasiIso X
  exact ⟨holomorphicConstantAugmentation X ≫ e.hom ≫ p, inferInstance⟩

/-- The actual logarithmic weight grades at all nonpositive indices have
cohomology only in their own degree. -/
theorem homology_zero (m n : ℤ) (hm : m ≤ 0) (hn : n ≠ m) :
    IsZero (((logWeight D).graded m).homology n) := by
  let F := homologyFunctor (ModuleSheaf ℂ X.space) (.up ℤ) n
  by_cases h0 : m < 0
  · exact F.map_isZero (LogarithmicNegativeWeight.graded_zero D m h0)
  have em : m = 0 := by omega
  subst m
  obtain ⟨f, hf⟩ := exists_zero_augmentation D
  letI : QuasiIso f := hf
  letI : IsIso (homologyMap f n) := inferInstance
  have hz : IsZero ((constantComplex ℂ X.space).homology n) :=
    isZero_single_obj_homology (.up ℤ) 0 (constantSheaf ℂ X.space) n hn
  exact hz.of_iso (asIso (homologyMap f n)).symm

#print axioms exists_zero_augmentation
#print axioms homology_zero

end CodexAIGC.LogarithmicNonpositiveGradedCohomology
