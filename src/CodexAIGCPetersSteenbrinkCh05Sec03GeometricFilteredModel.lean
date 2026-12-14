import CodexAIGCPetersSteenbrinkCh05Sec03GeometricWeightFaces
import CodexAIGCPetersSteenbrinkCh05Sec03GeometricHodgeFaces

/-!
# The existing filtered level model with its actual geometric faces

For a supplied geometric enhancement G, the original rational Godement
levels, the actual shifted W_(m+q) steps, the native logarithmic complexes
and the unshifted F^p steps now form the previously defined coherent
filtered cosimplicial model. Every horizontal arrow is identified below
with the prescribed geometric face, on the original level objects.

This is a construction of the existing interface, not a new replacement
structure. It does not use the old unanchored existence theorem. The
geometric enhancement is still an input. The full rational-to-logarithmic
comparison, filtered derived realization and mixed Hodge conditions are
separate obligations; none follows from this assembly alone.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- Assemble the original filtered-model interface from the specified
geometric rational/native faces and their uniquely restricted W/F faces. -/
def filteredModel : CoherentFilteredCosimplicialLogModel Y L where
  rational := G.coefficientCochains RationalCoefficients
  rationalTermIso := G.rationalTermIso
  weight := G.weightCochains
  weightTermIso := G.weightTermIso
  weightInclude := G.weightInclude
  weightAgrees := G.weightInclude_agrees
  weightMonotone := fun h => G.weightMonotone h
  weightMonotone_agrees := fun h => G.weightMonotone_agrees h
  native := G.nativeCochains
  nativeTermIso := G.nativeTermIso
  hodge := G.hodgeCochains
  hodgeTermIso := fun _ _ => Iso.refl _
  hodgeInclude := G.hodgeInclude
  hodgeAgrees := by
    intro p q
    change (L.level q).pushforwardHodgeInclusion q.len p ≫ 𝟙 _ =
      𝟙 _ ≫ (L.level q).pushforwardHodgeInclusion q.len p
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  hodgeAntitone := fun h => G.hodgeAntitone h
  hodgeAntitone_agrees := fun h => G.hodgeAntitone_agrees h

/-- The rational model uses the fixed Godement coface. -/
@[simp] theorem filteredModel_rational_map {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.filteredModel.rational.map f = G.coefficientFace RationalCoefficients f := rfl

/-- The weight model uses the unique restriction at cutoffs m+q and m+r. -/
@[simp] theorem filteredModel_weight_map (m : ℤ)
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (G.filteredModel.weight m).map f = G.weightFace m f := rfl

/-- The native model uses the original logarithmic pullback coface. -/
@[simp] theorem filteredModel_native_map {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.filteredModel.native.map f = G.nativeFace f := rfl

/-- The Hodge model restricts the native face at the same unshifted p. -/
@[simp] theorem filteredModel_hodge_map (p : ℤ)
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (G.filteredModel.hodge p).map f = G.hodgeFace p f := rfl

/-- The assembled weight inclusion is the original pushforward inclusion. -/
@[simp] theorem filteredModel_weightInclude_app (m : ℤ) (q : SemiSimplexCategory) :
    (G.filteredModel.weightInclude m).app q =
      (L.level q).pushforwardShiftedWeightInclusion q.len m := rfl

/-- The assembled Hodge inclusion is the original pushforward inclusion. -/
@[simp] theorem filteredModel_hodgeInclude_app (p : ℤ) (q : SemiSimplexCategory) :
    (G.filteredModel.hodgeInclude p).app q =
      (L.level q).pushforwardHodgeInclusion q.len p := rfl

/-- The increasing transitions retain their actual inclusion normalization. -/
@[simp] theorem filteredModel_weightMonotone_app {m n : ℤ}
    (h : m ≤ n) (q : SemiSimplexCategory) :
    (G.filteredModel.weightMonotone h).app q =
      (L.level q).weightTransition q.len h := rfl

/-- The decreasing transitions retain the existing Hodge restrictions. -/
@[simp] theorem filteredModel_hodgeAntitone_app {p s : ℤ}
    (h : p ≤ s) (q : SemiSimplexCategory) :
    (G.filteredModel.hodgeAntitone h).app q =
      (L.level q).hodgeTransition q.len h := rfl

/-- Geometrically anchored version of the filtered-model part of
Definition 5.32. The four families of equations use the model's own term
identifications, so existence no longer leaves its horizontal maps free.
This is conditional on G and does not assert a totalized mixed Hodge complex. -/
theorem definition_5_32_geometric_filters_exists :
    ∃ M : CoherentFilteredCosimplicialLogModel Y L,
      (∀ (q r : SemiSimplexCategory) (f : q ⟶ r),
        (M.rationalTermIso q).inv ≫ M.rational.map f ≫
          (M.rationalTermIso r).hom = G.coefficientFace RationalCoefficients f) ∧
      (∀ (m : ℤ) (q r : SemiSimplexCategory) (f : q ⟶ r),
        (M.weightTermIso m q).inv ≫ (M.weight m).map f ≫
          (M.weightTermIso m r).hom = G.weightFace m f) ∧
      (∀ (q r : SemiSimplexCategory) (f : q ⟶ r),
        (M.nativeTermIso q).inv ≫ M.native.map f ≫
          (M.nativeTermIso r).hom = G.nativeFace f) ∧
      (∀ (p : ℤ) (q r : SemiSimplexCategory) (f : q ⟶ r),
        (M.hodgeTermIso p q).inv ≫ (M.hodge p).map f ≫
          (M.hodgeTermIso p r).hom = G.hodgeFace p f) := by
  refine ⟨G.filteredModel, ?_, ?_, ?_, ?_⟩
  · intro q r f
    change 𝟙 _ ≫ G.coefficientFace RationalCoefficients f ≫ 𝟙 _ = _
    simp only [Category.comp_id, Category.id_comp]
  · intro m q r f
    change 𝟙 _ ≫ G.weightFace m f ≫ 𝟙 _ = _
    simp only [Category.comp_id, Category.id_comp]
  · intro q r f
    change 𝟙 _ ≫ G.nativeFace f ≫ 𝟙 _ = _
    simp only [Category.comp_id, Category.id_comp]
  · intro p q r f
    change 𝟙 _ ≫ G.hodgeFace p f ≫ 𝟙 _ = _
    simp only [Category.comp_id, Category.id_comp]

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
