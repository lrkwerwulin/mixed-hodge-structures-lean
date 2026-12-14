import CodexAIGCNativeGodementFamilyAdjunction

/-! Actual: the actual product-skyscraper family functor, applied to
the actual family of stalks, is naturally isomorphic to the native
degree-zero Godement functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def familyPointStalkIso (A : SheafCategory R X) (x : X) :
    (familyPointFunctor R X x).obj ((allStalksFunctor R X).obj A) ≅
      (pointFunctor R X x).obj A := Iso.refl _

def familyDegreeZeroIso :
    allStalksFunctor R X ⋙ familySkyscraperFunctor R X ≅ degreeZeroFunctor R X :=
  NatIso.ofComponents
    (fun A => piObjIso (familyPointFunctor R X) ((allStalksFunctor R X).obj A) ≪≫
      Pi.mapIso (familyPointStalkIso R X A) ≪≫
      (piObjIso (pointFunctor R X) A).symm)
    (by
      intro A B f
      apply (cancel_mono (piObjIso (pointFunctor R X) B).hom).mp
      apply Pi.hom_ext
      intro x
      dsimp only [Functor.comp_obj, degreeZeroFunctor]
      simp only [Iso.symm_hom, Functor.comp_map, Iso.trans_hom, Category.assoc,
        piObjIso_hom_comp_π]
      rw [(Pi.π (pointFunctor R X) x).naturality f]
      simp only [piObjIso_inv_comp_π, piObjIso_inv_comp_π_assoc, Pi.mapIso_hom_π, Pi.mapIso_hom_π_assoc,
        piObjIso_hom_comp_π_assoc]

      rw [← Category.assoc, (Pi.π (familyPointFunctor R X) x).naturality, Category.assoc]
      dsimp only [familyPointStalkIso, familyPointFunctor, allStalksFunctor, pointFunctor, Functor.comp_obj, Discrete.functor]

      rfl)

instance familySkyscraper_additive : (familySkyscraperFunctor R X).Additive :=
  Functor.additive_of_preserves_binary_products _

end CodexAIGC.MixedHodge.NativeGodement

