import CodexAIGCMixedConeGraded
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open Complexification
variable {K L : FilteredRationalCochainComplex.{u}}

abbrev mixedConeNumeratorEquiv (f : Map K L) (m i : ℤ) :
    ((mixedCone f).weight i).step m ≃ₗ[ℚ]
      (K.weight (i+1)).step (m-1) × (L.weight i).step m :=
  (comapNumeratorEquiv (coneCoordinates f.chainMap i) _).trans
    (MixedHodgeStructure.productNumeratorEquiv _ _)

abbrev mixedConeComplexNumeratorEquiv (f : Map K L) (m i : ℤ) :
    Carrier (((mixedCone f).weight i).step m) ≃ₗ[ℂ]
      Carrier ((K.weight (i+1)).step (m-1)) × Carrier ((L.weight i).step m) :=
  ((mixedConeNumeratorEquiv f m i).baseChange ℚ ℂ _ _).trans
    (TensorProduct.prodRight ℚ ℂ ℂ _ _)

abbrev mixedConeComplexGradedEquiv (f : Map K L) (m i : ℤ) :
    Carrier (((mixedCone f).weight i).Graded m) ≃ₗ[ℂ]
      Carrier ((K.weight (i+1)).Graded (m-1)) × Carrier ((L.weight i).Graded m) :=
  ((mixedConeGradedEquiv f m i).baseChange ℚ ℂ _ _).trans
    (TensorProduct.prodRight ℚ ℂ ℂ _ _)

theorem mixedConeComplexNumerator_naturality (f : Map K L) (m i : ℤ) :
    (coneComplexCoordinates f.chainMap i).toLinearMap.comp
      ((((mixedCone f).weight i).step m).subtype.baseChange ℂ) =
    ((((K.weight (i+1)).step (m-1)).subtype.baseChange ℂ).prodMap
      (((L.weight i).step m).subtype.baseChange ℂ)).comp
        (mixedConeComplexNumeratorEquiv f m i).toLinearMap := by
  ext <;> rfl

theorem mixedConeComplexGraded_naturality (f : Map K L) (m i : ℤ) :
    (mixedConeComplexGradedEquiv f m i).toLinearMap.comp
      (complexGradedProjection (((mixedCone f).weight i).step m)
        (((mixedCone f).weight i).step (m-1))) =
    ((complexGradedProjection ((K.weight (i+1)).step (m-1))
      ((K.weight (i+1)).step (m-1-1))).prodMap
      (complexGradedProjection ((L.weight i).step m) ((L.weight i).step (m-1)))).comp
        (mixedConeComplexNumeratorEquiv f m i).toLinearMap := by
  ext <;> rfl

/-- The graded splitting respects the actual induced Hodge filtration. -/
theorem mixedConeGradedHodge_step (f : Map K L) (m i p : ℤ) :
    ((mixedCone f).gradedHodge m i).step p =
      (((K.gradedHodge (m-1) (i+1)).step p).prod ((L.gradedHodge m i).step p)).comap
        (mixedConeComplexGradedEquiv f m i).toLinearMap := by
  change ((((K.hodge (i+1)).step p).prod ((L.hodge i).step p)).comap
    (coneComplexCoordinates f.chainMap i).toLinearMap |>.comap
      ((((mixedCone f).weight i).step m).subtype.baseChange ℂ) |>.map
      (complexGradedProjection (((mixedCone f).weight i).step m)
        (((mixedCone f).weight i).step (m-1)))) = _
  rw [← Submodule.comap_comp, mixedConeComplexNumerator_naturality,
    Submodule.comap_comp, LinearMap.prodMap_comap_prod]
  rw [MixedHodgeStructure.map_comap_equiv_square _ _ _ _
    (mixedConeComplexGraded_naturality f m i), LinearMap.prodMap_map_prod]
  rfl

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
