import CodexAIGCFiberNeighborhoodConstantUnit

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {X : TopCat} (K : Set X) (U : OpenNeighborhood K)

/-- A neighborhood restriction of the constant resolution commutes with the
augmentation used to compute ordinary pullback to the fiber. -/
theorem neighborhoodRestrictionComplex_augmentation
    {I : CochainComplex (ModuleSheaf R X) ℤ} (a : constantComplex R X ⟶ I) :
    (constantPullbackUnitComplex R U.val.inclusion' ≫
      inverseImageComplexMap R U.val.inclusion' a) ≫
      neighborhoodRestrictionComplex R K U I =
    Classical.choose (exists_constantDirectImageComplex R (toNeighborhood K U)) ≫
      directImageComplexMap R (toNeighborhood K U)
        (constantPullbackUnitComplex R (subsetInclusion K) ≫
          inverseImageComplexMap R (subsetInclusion K) a) := by
  let e := U.val.inclusion'
  let p := toNeighborhood K U
  let q := subsetInclusion K
  have hN : inverseImageComplexMap R e a ≫ neighborhoodRestrictionComplex R K U I =
      neighborhoodRestrictionComplex R K U (constantComplex R X) ≫
        directImageComplexMap R p (inverseImageComplexMap R q a) := by
    apply HomologicalComplex.hom_ext
    intro i
    exact neighborhoodRestrictionMap_naturality R K U (a.f i)
  rw [Category.assoc, hN, ← Category.assoc, neighborhoodRestrictionComplex_constant,
    Category.assoc, ← CodexAIGC.DirectImageComposition.map_comp]

#print axioms neighborhoodRestrictionComplex_augmentation

end CodexAIGC.ProperBaseChange
