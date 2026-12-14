import CodexAIGCNativeSheafFilteredMorphismData

/-! A weighted map induced by an actual cochain map. Each step map is
the unique factorization through the target subobject inclusion. -/

noncomputable section
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves

variable {R : Type} [CommRing R] {X : TopCat}

def WeightedMap.ofFactors {C D : BoundedFiltered R X} (f : C.complex ⟶ D.complex)
    (h : ∀ a : ℤ, (D.weight.step a).Factors ((C.weight.step a).arrow ≫ f)) :
    WeightedMap C D where
  chainMap := f
  weightMap a := (D.weight.step a).factorThru ((C.weight.step a).arrow ≫ f) (h a)
  comm a := Subobject.factorThru_arrow _ _ _

@[simp] theorem WeightedMap.ofFactors_chainMap {C D : BoundedFiltered R X}
    (f : C.complex ⟶ D.complex)
    (h : ∀ a : ℤ, (D.weight.step a).Factors ((C.weight.step a).arrow ≫ f)) :
    (WeightedMap.ofFactors f h).chainMap = f := rfl

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
