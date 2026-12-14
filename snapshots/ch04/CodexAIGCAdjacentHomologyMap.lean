import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Abelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.AdjacentHomologyMap

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- Naturality for the actual homology maps and the canonical change of
adjacent indices. -/
theorem comm (φ : K ⟶ L) (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k) :
    HomologicalComplex.homologyMap φ j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' C c i j k).map φ) := by
  have h := congrArg (fun f : K.sc j ⟶ L.sc' i j k => ShortComplex.homologyMap f)
    ((HomologicalComplex.natIsoSc' C c i j k hi hk).hom.naturality φ)
  simpa only [ShortComplex.homologyMap_comp, HomologicalComplex.homologyMap,
    HomologicalComplex.homologyIsoSc', ShortComplex.homologyMapIso_hom,
    HomologicalComplex.isoSc', Iso.app_hom] using h

/-- The canonical homology-map conjugation, rather than an unspecified
isomorphism of source and target homology objects. -/
theorem formula (φ : K ⟶ L) (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k) :
    HomologicalComplex.homologyMap φ j =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' C c i j k).map φ) ≫
          (L.homologyIsoSc' i j k hi hk).inv := by
  apply (cancel_mono (L.homologyIsoSc' i j k hi hk).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact comm φ i j k hi hk

theorem isIso_of_adjacent (φ : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k)
    (h : IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' C c i j k).map φ))) :
    IsIso (HomologicalComplex.homologyMap φ j) := by
  letI := h
  rw [formula φ i j k hi hk]
  infer_instance

end CodexAIGC.AdjacentHomologyMap

#print axioms CodexAIGC.AdjacentHomologyMap.comm
#print axioms CodexAIGC.AdjacentHomologyMap.formula
#print axioms CodexAIGC.AdjacentHomologyMap.isIso_of_adjacent
