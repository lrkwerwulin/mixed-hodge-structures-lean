import CodexAIGCNativeGodementResolutionExactFunctor
import CodexAIGCNativeGodementFamilyExactness
import Mathlib.Topology.Sheaves.Functors

/-!
# Exactness of a fixed Godement resolution degree after spatial direct image

Every fixed Godement resolution degree is a product of skyscraper sheaves,
applied to an iterated Godement quotient.  Epic maps become epic on every
open-set section.  Ordinary spatial direct image evaluates those same maps
on inverse-image opens, so its composite with a fixed Godement degree is
exact.

This concerns `f_* G^n` on the category of sheaves.  It does not assert that
ordinary `f_*` is exact, or that `f_* Gtot` preserves unbounded totalizations.
The finite-diagonal totalization step for bounded complexes is separate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.NativeGodement.DirectImageDegreeExactness

variable (R : Type) [CommRing R] (X : TopCat)

/-- The product-skyscraper family functor is epic on every actual module
of sections, a stronger assertion than its sheaf-level epimorphism. -/
theorem familySkyscraper_map_app_epi {A B : ModuleFamily R X}
    (u : A ⟶ B) [Epi u] (U : (Opens X)ᵒᵖ) :
    Epi (((familySkyscraperFunctor R X).map u).hom.app U) := by
  let H := openSectionsFunctor R X U
  let p := fun x => (familyPointFunctor R X x).map u
  letI : ∀ x, Epi (H.map (p x)) := fun x =>
    skyscraper_map_app_epi R X x (u.app (Discrete.mk x)) U
  letI : Epi (H.map (Limits.Pi.map p)) :=
    mapPiMap_epi_of_components R H p
  letI : Epi (H.map ((familySkyscraperFunctor R X).map u) ≫
      H.map (piObjIso (familyPointFunctor R X) B).hom) := by
    rw [← Functor.map_comp, familySkyscraper_map_product_square, Functor.map_comp]
    infer_instance
  exact (epi_comp_iff_of_isIso
    (H.map ((familySkyscraperFunctor R X).map u))
    (H.map (piObjIso (familyPointFunctor R X) B).hom)).mp inferInstance

/-- The actual degree-zero Godement functor maps sheaf epimorphisms to
epimorphisms on all open-set sections. -/
theorem degreeZero_map_app_epi {A B : SheafCategory R X}
    (u : A ⟶ B) [Epi u] (U : (Opens X)ᵒᵖ) :
    Epi (((degreeZeroFunctor R X).map u).hom.app U) := by
  let H := openSectionsFunctor R X U
  let F := allStalksFunctor R X ⋙ familySkyscraperFunctor R X
  let e := familyDegreeZeroIso R X
  letI : Epi ((allStalksFunctor R X).map u) := by infer_instance
  letI : Epi (H.map (F.map u)) :=
    familySkyscraper_map_app_epi R X ((allStalksFunctor R X).map u) U
  have hu : (degreeZeroFunctor R X).map u =
      (e.app A).inv ≫ F.map u ≫ (e.app B).hom := by
    have hn := e.hom.naturality u
    change F.map u ≫ (e.app B).hom =
      (e.app A).hom ≫ (degreeZeroFunctor R X).map u at hn
    rw [hn, Iso.inv_hom_id_assoc]
  change Epi (H.map ((degreeZeroFunctor R X).map u))
  rw [hu, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The stronger sectionwise property persists in every natural
resolution degree because the iterated quotient functor is exact. -/
theorem degree_map_app_epi (n : ℕ) {A B : SheafCategory R X}
    (u : A ⟶ B) [Epi u] (U : (Opens X)ᵒᵖ) :
    Epi (((degreeFunctor R X n).map u).hom.app U) := by
  letI : PreservesFiniteColimits (quotientIterFunctor R X n) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  letI : Epi ((quotientIterFunctor R X n).map u) := by infer_instance
  exact degreeZero_map_app_epi R X ((quotientIterFunctor R X n).map u) U

variable {S T : TopCat}

/-- Fixed resolution degree followed by the specified spatial pushforward. -/
def functor (f : S ⟶ T) (n : ℕ) : SheafCategory R S ⥤ SheafCategory R T :=
  degreeFunctor R S n ⋙ TopCat.Sheaf.pushforward (ModuleCat R) f

instance preservesEpimorphisms (f : S ⟶ T) (n : ℕ) :
    (functor R f n).PreservesEpimorphisms where
  preserves {A B} u hu := by
    letI := hu
    apply (TopCat.Sheaf.forget (ModuleCat R) T).epi_of_epi_map
    apply (NatTrans.epi_iff_epi_app _).mpr
    intro U
    change Epi (((degreeFunctor R S n).map u).hom.app
      (op (Opens.comap f.hom U.unop)))
    exact degree_map_app_epi R S n u (op (Opens.comap f.hom U.unop))

instance preservesFiniteLimits (f : S ⟶ T) (n : ℕ) :
    PreservesFiniteLimits (functor R f n) := by
  letI : PreservesFiniteLimits (degreeFunctor R S n) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  letI : (TopCat.Sheaf.pushforward (ModuleCat R) f).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  dsimp only [functor]
  infer_instance

instance additive (f : S ⟶ T) (n : ℕ) : (functor R f n).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Exactness is proved only for the actual composite with the fixed
Godement resolution degree. -/
instance preservesHomology (f : S ⟶ T) (n : ℕ) :
    (functor R f n).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

end CodexAIGC.MixedHodge.NativeGodement.DirectImageDegreeExactness
