import CodexAIGCNativeGodementAugmentationMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! Actual: the genuine family of all stalks is left adjoint to
the genuine product of skyscraper sheaves of a family of modules. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

abbrev ModuleFamily := Discrete X ⥤ ModuleCat.{u} R

def allStalksFunctor : SheafCategory R X ⥤ ModuleFamily R X where
  obj A := Discrete.functor (fun x =>
    ((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj A))
  map f := Discrete.natTrans (fun x =>
    (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x.as).map f)
  map_id A := by ext x; simp [CategoryTheory.Functor.map_id]
  map_comp f g := by ext x; simp [CategoryTheory.Functor.map_comp]

def familyPointFunctor (x : X) : ModuleFamily R X ⥤ SheafCategory R X where
  obj A := (skyscraperSheafFunctor (C := ModuleCat.{u} R) x).obj (A.obj (Discrete.mk x))
  map f := (skyscraperSheafFunctor (C := ModuleCat.{u} R) x).map (f.app (Discrete.mk x))
  map_id A := by simp
  map_comp f g := by simp

abbrev familySkyscraperFunctor : ModuleFamily R X ⥤ SheafCategory R X :=
  ∏ᶜ (familyPointFunctor R X)

def familyProjection (x : X) : familySkyscraperFunctor R X ⟶ familyPointFunctor R X x :=
  Pi.π (familyPointFunctor R X) x

def familyHomEquiv (S : SheafCategory R X) (A : ModuleFamily R X) :
    ((allStalksFunctor R X).obj S ⟶ A) ≃
      (S ⟶ (familySkyscraperFunctor R X).obj A) where
  toFun α := Pi.lift (f := fun x => (familyPointFunctor R X x).obj A) (fun x =>
    (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).homEquiv S
      (A.obj (Discrete.mk x)) (α.app (Discrete.mk x))) ≫
        (piObjIso (familyPointFunctor R X) A).inv
  invFun β := Discrete.natTrans (fun x =>
    ((stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x.as).homEquiv S
      (A.obj x)).symm (β ≫ (familyProjection R X x.as).app A))
  left_inv α := by
    apply NatTrans.ext
    funext ⟨x⟩
    dsimp only [Discrete.natTrans_app, familyPointFunctor]
    simp only [Category.assoc, familyProjection, piObjIso_inv_comp_π]
    dsimp only [familyPointFunctor]
    rw [Limits.Pi.lift_π, Equiv.symm_apply_apply]
  right_inv β := by
    apply (cancel_mono (piObjIso (familyPointFunctor R X) A).hom).mp
    apply Pi.hom_ext
    intro x
    dsimp only [familyPointFunctor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.lift_π,
      Discrete.natTrans_app, Equiv.apply_symm_apply]
    simpa only [familyPointFunctor, familyProjection] using (congrArg (fun k => β ≫ k) (piObjIso_hom_comp_π (familyPointFunctor R X) A x)).symm

def allStalksFamilyAdjunction : allStalksFunctor R X ⊣ familySkyscraperFunctor R X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := familyHomEquiv R X
      homEquiv_naturality_left_symm := by
        intro S' S A f g
        apply NatTrans.ext
        funext ⟨x⟩
        simp only [familyHomEquiv, Equiv.coe_fn_symm_mk, Discrete.natTrans_app, NatTrans.comp_app]
        dsimp only [allStalksFunctor, Discrete.functor]
        simp only [Discrete.natTrans_app]
        simpa only [Category.assoc] using (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).homEquiv_naturality_left_symm f (g ≫ (familyProjection R X x).app A)
      homEquiv_naturality_right := by
        intro S A B f g
        apply (cancel_mono (piObjIso (familyPointFunctor R X) B).hom).mp
        apply Pi.hom_ext
        intro x
        simp only [Category.assoc,piObjIso_hom_comp_π]
        change _ = (familyHomEquiv R X S A) f ≫ ((familySkyscraperFunctor R X).map g ≫ (familyProjection R X x).app B)
        rw [(familyProjection R X x).naturality]
        simp only [familyHomEquiv, Equiv.coe_fn_mk]
        simp only [Category.assoc, familyProjection, piObjIso_inv_comp_π, piObjIso_inv_comp_π_assoc]
        simp only [← Category.assoc, Limits.Pi.lift_π]
        simpa only [NatTrans.comp_app, familyPointFunctor] using
          (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).homEquiv_naturality_right
            (f.app (Discrete.mk x)) (g.app (Discrete.mk x)) }

instance familySkyscraper_isRightAdjoint : (familySkyscraperFunctor R X).IsRightAdjoint :=
  (allStalksFamilyAdjunction R X).isRightAdjoint

instance allStalks_preservesMonomorphisms : (allStalksFunctor R X).PreservesMonomorphisms where
  preserves f hf := by
    letI := hf
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro x
    change Mono ((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x.as).map f)
    infer_instance

instance familySkyscraper_preservesInjectiveObjects :
    (familySkyscraperFunctor R X).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (allStalksFamilyAdjunction R X)

end CodexAIGC.MixedHodge.NativeGodement

