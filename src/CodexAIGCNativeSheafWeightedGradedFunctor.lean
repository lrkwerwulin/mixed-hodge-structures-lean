import CodexAIGCNativeSheafWeightedMaps
import CodexAIGCBoundedCochainComparisons

/-! Prepared: genuine grade and forget functors of native weighted sheaf
complexes, suitable for raw kappa diagrams. Filtered-QI means actual QI on
the actual cokernel grades; no global RΓ statement is built into it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits
variable (R : Type) [CommRing R] (X : TopCat)

def forgetWeighted : BoundedFiltered R X ⥤
    Comparison.BoundedCochain (NativeModuleSheaves.ModuleSheaf R X) where
  obj C := { complex := C.complex, boundedBelow := C.boundedBelow }
  map f := f.chainMap
  map_id _ := rfl
  map_comp _ _ := rfl

def gradedFunctor (a : ℤ) : BoundedFiltered R X ⥤ Complex R X where
  obj C := C.weight.graded a
  map f := f.gradedMap a
  map_id C := by
    change cokernel.map (C.weight.gradedInclusion a) (C.weight.gradedInclusion a)
      (𝟙 _) (𝟙 _) (by simp) = 𝟙 _
    exact cokernel.map_id (C.weight.gradedInclusion a) (𝟙 _) (by simp)
  map_comp {C D E} f g := by
    change WeightedMap.gradedMap (WeightedMap.comp g f) a =
      WeightedMap.gradedMap f a ≫ WeightedMap.gradedMap g a
    apply (cancel_epi (cokernel.π (C.weight.gradedInclusion a))).mp
    simp [WeightedMap.gradedMap, WeightedMap.comp, cokernel.map, Category.assoc]
def FilteredQuasiIso {C D : BoundedFiltered R X} (f : C ⟶ D) : Prop :=
  ∀ a : ℤ, QuasiIso ((gradedFunctor R X a).map f)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData