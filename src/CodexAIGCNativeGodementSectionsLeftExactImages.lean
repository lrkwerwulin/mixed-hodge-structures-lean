import CodexAIGCNativeGodementSectionsImages
import CodexAIGCLeftExactSubobjectIntersections

/-! Prepared, unverified: Γ-total preserves finite limits, and it preserves
images of bounded source arrows by the actual local image factorisation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits ExactFunctorFiltrations
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance nativeGodementTotalComplexFunctor_leftExact :
    PreservesFiniteLimits (nativeGodementTotalComplexFunctor R X) := by
  have h : (nativeGodementTotalComplexFunctor R X).PreservesHomology := inferInstance
  have hp : PreservesFiniteLimits (nativeGodementTotalComplexFunctor R X) ∧
      PreservesFiniteColimits (nativeGodementTotalComplexFunctor R X) :=
    ((nativeGodementTotalComplexFunctor R X).exact_tfae.out 2 3).mp h
  exact hp.1

instance nativeGodementSectionsComplexFunctor_leftExact :
    PreservesFiniteLimits (nativeGodementSectionsComplexFunctor R X) := by
  unfold nativeGodementSectionsComplexFunctor
  infer_instance

lemma nativeGodementSections_mappedImage
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L)
    (d : ℤ) [K.IsStrictlyGE d] :
    mappedSubobject (nativeGodementSectionsComplexFunctor R X) (imageSubobject f) =
      imageSubobject ((nativeGodementSectionsComplexFunctor R X).map f) := by
  let F := nativeGodementSectionsComplexFunctor R X
  let e : F.obj (imageSubobject f : CochainComplex (ModuleSheaf R X) ℤ) ≅
      image (F.map f) :=
    F.mapIso (imageSubobjectIso f) ≪≫ (nativeGodementSectionsImageIso R X f d).symm
  apply Subobject.mk_eq_mk_of_comm _ _ e
  dsimp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc]
  have hi := nativeGodementSectionsImageIso_hom_ι R X f d
  have hinv : (nativeGodementSectionsImageIso R X f d).inv ≫ image.ι (F.map f) =
      F.map (image.ι f) := by
    rw [← hi, Iso.inv_hom_id_assoc]
  rw [hinv, ← F.map_comp, imageSubobject_arrow]

end CodexAIGC.MixedHodge.NativeModuleSheaves