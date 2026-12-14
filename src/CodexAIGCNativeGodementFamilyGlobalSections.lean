import CodexAIGCNativeGodementFamilyExactness
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! Actual: global sections of actual product-skyscraper families
are naturally the actual product of the input modules, hence the
composite functor preserves homology by module AB4-star. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

/-- The actual sections functor with its native topological-sheaf domain explicit. -/
def nativeGodementGlobalSections : SheafCategory R X ⥤ ModuleCat.{u} R where
  obj A := (NativeModuleSheaves.nativeGlobalSections R X).obj A
  map f := (NativeModuleSheaves.nativeGlobalSections R X).map f
  map_id A := (NativeModuleSheaves.nativeGlobalSections R X).map_id A
  map_comp f g := (NativeModuleSheaves.nativeGlobalSections R X).map_comp f g

def nativeGodementGlobalSectionsIso : nativeGodementGlobalSections R X ≅
    NativeModuleSheaves.nativeGlobalSections R X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro A B f; simp [nativeGodementGlobalSections])

instance nativeGodementGlobalSections_isRightAdjoint :
    (nativeGodementGlobalSections R X).IsRightAdjoint := by
  letI : (NativeModuleSheaves.nativeGlobalSections R X).IsRightAdjoint := by
    unfold NativeModuleSheaves.nativeGlobalSections
    infer_instance
  exact Functor.isRightAdjoint_of_iso (nativeGodementGlobalSectionsIso R X).symm

instance nativeGodementGlobalSections_additive :
    (nativeGodementGlobalSections R X).Additive :=
  Functor.additive_of_preserves_binary_products _

def godementSkyscraperGlobalSectionsIso (x : X) :
    skyscraperSheafFunctor (C := ModuleCat.{u} R) x ⋙
      nativeGodementGlobalSections R X ≅ 𝟭 (ModuleCat.{u} R) :=
  Functor.isoWhiskerLeft (skyscraperSheafFunctor x)
    (nativeGodementGlobalSectionsIso R X) ≪≫ skyscraperGlobalSectionsIso R X x

def godementSkyscraperObjIso (A : ModuleFamily R X) (x : X) :
    (nativeGodementGlobalSections R X).obj ((familyPointFunctor R X x).obj A) ≅
      A.obj (Discrete.mk x) :=
  (godementSkyscraperGlobalSectionsIso R X x).app (A.obj (Discrete.mk x))

lemma godementSkyscraperObjIso_naturality {A B : ModuleFamily R X}
    (f : A ⟶ B) (x : X) :
    (nativeGodementGlobalSections R X).map ((familyPointFunctor R X x).map f) ≫
        (godementSkyscraperObjIso R X B x).hom =
      (godementSkyscraperObjIso R X A x).hom ≫ f.app (Discrete.mk x) := by
  change (skyscraperSheafFunctor x ⋙ nativeGodementGlobalSections R X).map
      (f.app (Discrete.mk x)) ≫
      ((godementSkyscraperGlobalSectionsIso R X x).app (B.obj (Discrete.mk x))).hom =
    ((godementSkyscraperGlobalSectionsIso R X x).app (A.obj (Discrete.mk x))).hom ≫
      (𝟭 (ModuleCat.{u} R)).map (f.app (Discrete.mk x))
  exact (godementSkyscraperGlobalSectionsIso R X x).hom.naturality (f.app (Discrete.mk x))

def familyGlobalSectionsComponentIso (A : ModuleFamily R X) :
    (nativeGodementGlobalSections R X).obj
      ((familySkyscraperFunctor R X).obj A) ≅ limit A :=
  (nativeGodementGlobalSections R X).mapIso
    (piObjIso (familyPointFunctor R X) A) ≪≫
  PreservesProduct.iso (nativeGodementGlobalSections R X)
    (fun x => (familyPointFunctor R X x).obj A) ≪≫
  Pi.mapIso (godementSkyscraperObjIso R X A) ≪≫
  Pi.isoLimit A

@[reassoc]
lemma familyGlobalSectionsComponentIso_hom_π (A : ModuleFamily R X) (x : X) :
    (familyGlobalSectionsComponentIso R X A).hom ≫ limit.π A (Discrete.mk x) =
      (nativeGodementGlobalSections R X).map ((familyProjection R X x).app A) ≫
        (godementSkyscraperObjIso R X A x).hom := by
  simp only [Functor.mapIso_hom, familyGlobalSectionsComponentIso,Iso.trans_hom,Category.assoc,
    Pi.isoLimit_hom_π,Pi.mapIso_hom_π,PreservesProduct.iso_hom,piComparison_comp_π_assoc]
  rw [← Category.assoc,← CategoryTheory.Functor.map_comp,piObjIso_hom_comp_π]
  rfl

def familyTypedGlobalSectionsIso :
    familySkyscraperFunctor R X ⋙ nativeGodementGlobalSections R X ≅
      lim (J := Discrete X) (C := ModuleCat.{u} R) :=
  NatIso.ofComponents (familyGlobalSectionsComponentIso R X)
    (by
      intro A B f
      apply limit.hom_ext
      intro x
      cases x with
      | mk x =>
        dsimp only [Functor.comp_obj, Functor.comp_map, lim]
        simp only [Category.assoc,familyGlobalSectionsComponentIso_hom_π,familyGlobalSectionsComponentIso_hom_π_assoc,limMap_π]
        rw [← Category.assoc,← CategoryTheory.Functor.map_comp,
          (familyProjection R X x).naturality f,CategoryTheory.Functor.map_comp,
          Category.assoc]
        simpa only [Category.assoc] using
          congrArg (fun k => (nativeGodementGlobalSections R X).map
            ((familyProjection R X x).app A) ≫ k)
            (godementSkyscraperObjIso_naturality R X f x))

def familyGlobalSectionsIso :
    familySkyscraperFunctor R X ⋙ NativeModuleSheaves.nativeGlobalSections R X ≅
      lim (J := Discrete X) (C := ModuleCat.{u} R) :=
  Functor.isoWhiskerLeft (familySkyscraperFunctor R X)
    (nativeGodementGlobalSectionsIso R X).symm ≪≫ familyTypedGlobalSectionsIso R X

instance familySkyscraperGlobalSections_additive :
    (familySkyscraperFunctor R X ⋙ NativeModuleSheaves.nativeGlobalSections R X).Additive := by
  letI := preservesFiniteLimits_of_natIso (familyGlobalSectionsIso R X).symm
  exact Functor.additive_of_preserves_binary_products _

instance familySkyscraper_globalSections_preservesHomology :
    (familySkyscraperFunctor R X ⋙ NativeModuleSheaves.nativeGlobalSections R X).PreservesHomology := by
  letI := preservesFiniteLimits_of_natIso (familyGlobalSectionsIso R X).symm
  letI := preservesFiniteColimits_of_natIso (familyGlobalSectionsIso R X).symm
  infer_instance

end CodexAIGC.MixedHodge.NativeGodement

