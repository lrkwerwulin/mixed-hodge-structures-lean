import CodexAIGCOpenEmbeddingSheafAdjunction
import CodexAIGCNativeGlobalSectionsScalarComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.OpenSectionsComparison
open NativeModuleSheaves NativeSheafCoefficients

def eval (R : Type) [CommRing R] {T : TopCat} (O : Opens T) : ModuleSheaf R T ⥤ ModuleCat R :=
  sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R) ⋙
    (evaluation (Opens T)ᵒᵖ (ModuleCat R)).obj (op O)

instance eval_additive (R : Type) [CommRing R] {T : TopCat} (O : Opens T) :
    (eval R O).Additive where
  map_add := by intros; rfl

instance eval_zero (R : Type) [CommRing R] {T : TopCat} (O : Opens T) :
    (eval R O).PreservesZeroMorphisms where
  map_zero := by intros; rfl

def unit (R : Type) [CommRing R] {T : TopCat} (O : Opens T) (A : ModuleSheaf R T) :
    A.obj.obj (op O) ⟶ ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A).obj.obj (op ⊤) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').unit.app A).hom.app
    (op O) ≫ eqToHom (congrArg (fun V : Opens (TopCat.of O) =>
      ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A).obj.obj (op V))
        (Opens.inclusion'_map_eq_top O))

instance unit_isIso (R : Type) [CommRing R] {T : TopCat} (O : Opens T) (A : ModuleSheaf R T) :
    IsIso (unit R O A) := by
  letI := CodexAIGC.OpenEmbeddingSheafAdjunction.open_unit_isIso R O A
  dsimp only [unit]
  infer_instance

theorem unit_natural (R : Type) [CommRing R] {T : TopCat} (O : Opens T)
    {A B : ModuleSheaf R T} (u : A ⟶ B) :
    u.hom.app (op O) ≫ unit R O B = unit R O A ≫
      ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').map u).hom.app (op ⊤) := by
  let F := TopCat.Sheaf.pullback (ModuleCat R) O.inclusion'
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').unit
  let H (Z : ModuleSheaf R T) := (η.app Z).hom.app (op O)
  let E (Z : ModuleSheaf R T) := eqToHom (congrArg
    (fun V : Opens (TopCat.of O) => (F.obj Z).obj.obj (op V)) (Opens.inclusion'_map_eq_top O))
  have hn : u.hom.app (op O) ≫ H B = H A ≫
      (F.map u).hom.app (op ((Opens.map O.inclusion').obj O)) :=
    NatTrans.congr_app (congrArg (fun t => t.hom) (η.naturality u)) (op O)
  have he : (F.map u).hom.app (op ((Opens.map O.inclusion').obj O)) ≫ E B =
      E A ≫ (F.map u).hom.app (op ⊤) :=
    eqToHom_naturality (fun V : Opens (TopCat.of O) => (F.map u).hom.app (op V))
      (Opens.inclusion'_map_eq_top O)
  change u.hom.app (op O) ≫ (H B ≫ E B) = (H A ≫ E A) ≫ (F.map u).hom.app (op ⊤)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ E B) hn).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun t => H A ≫ t) he).trans (Category.assoc _ _ _).symm)))

def unitNat (R : Type) [CommRing R] {T : TopCat} (O : Opens T) :
    eval R O ⟶ TopCat.Sheaf.pullback (ModuleCat R) O.inclusion' ⋙ wholeSections (TopCat.of O) R where
  app A := unit R O A
  naturality := by intro A B u; exact unit_natural R O u

def iso (R : Type) [CommRing R] {T : TopCat} (O : Opens T) :
    TopCat.Sheaf.pullback (ModuleCat R) O.inclusion' ⋙ nativeGlobalSections R (TopCat.of O) ≅
      eval R O := by
  letI (A : ModuleSheaf R T) : IsIso ((unitNat R O).app A) := unit_isIso R O A
  letI : IsIso (unitNat R O) := NatIso.isIso_of_isIso_app _
  exact Functor.isoWhiskerLeft _ (globalSectionsWholeIso (TopCat.of O) R) ≪≫ (asIso (unitNat R O)).symm

theorem iso_hom_app (R : Type) [CommRing R] {T : TopCat} (O : Opens T) (A : ModuleSheaf R T) :
    (iso R O).hom.app A =
      (globalSectionsWholeIso (TopCat.of O) R).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A) ≫ inv (unit R O A) := by
  letI (B : ModuleSheaf R T) : IsIso ((unitNat R O).app B) := unit_isIso R O B
  letI : IsIso (unitNat R O) := NatIso.isIso_of_isIso_app _
  change (globalSectionsWholeIso (TopCat.of O) R).hom.app
      ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A) ≫
        (inv (unitNat R O)).app A = _
  rw [NatIso.isIso_inv_app]
  rfl

end CodexAIGC.MixedHodge.OpenSectionsComparison
