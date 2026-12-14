import CodexAIGCRingExtendToFunctorMap
import CodexAIGCComplexAdjunction
import CodexAIGCFlatComparisonExtension

/-! The actual scalar adjunction and extension of a complex by zero
commute through the canonical change of degree coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.ScalarAdjointExtension

open MixedHodge.NativeModuleSheaves MixedHodge.Comparison

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
variable {ι ι' : Type} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')

private abbrev L := ModuleCat.extendScalars.{0,0,0} f
private abbrev U := ModuleCat.restrictScalars.{0,0,0} f
private abbrev adj := ModuleCat.extendRestrictScalarsAdj f

theorem adjoint {C : HomologicalComplex (ModuleCat R) c}
    {D : HomologicalComplex (ModuleCat S) c}
    (g : C ⟶ ((U f).mapHomologicalComplex c).obj D) :
    complexAdjoint (adj f) c' (RingExtendToFunctorMap.map (U f) D e g) =
      (nativeFunctorMapComplexExtendIso (L f) C e).hom ≫
        extendMap (complexAdjoint (adj f) c g) e := by
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    change ((adj f).homEquiv _ _).symm ((RingExtendToFunctorMap.map (U f) D e g).f (e.f i)) =
      (nativeFunctorMapComplexExtendIso (L f) C e).hom.f (e.f i) ≫
        (extendMap (complexAdjoint (adj f) c g) e).f (e.f i)
    rw [RingExtendToFunctorMap.map_f, RingExtendToFunctorMap.comparison_hom_f,
      extendMap_f _ _ rfl, (adj f).homEquiv_naturality_left_symm,
      (adj f).homEquiv_naturality_right_symm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc] <;> rfl
  · exact ((L f).map_isZero (C.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩))).eq_of_src _ _

end CodexAIGC.ScalarAdjointExtension

#print axioms CodexAIGC.ScalarAdjointExtension.adjoint
