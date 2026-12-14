import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor
import Mathlib.Topology.Sheaves.Stalks

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

namespace CodexAIGC.ModuleTensorStalk

variable {R : Type} [CommRing R] {T : TopCat.{0}}

/-- The sectionwise tensor product of two module-valued presheaves. -/
def tensorPresheaf (P Q : T.Presheaf (ModuleCat R)) : T.Presheaf (ModuleCat R) :=
  Functor.diag (Opens T)ᵒᵖ ⋙ Functor.uncurry.obj
    (((Functor.whiskeringLeft₂ (ModuleCat R)).obj P).obj Q |>.obj
      (MonoidalCategory.curriedTensor (ModuleCat R)))

private def tensorCocone (P Q : T.Presheaf (ModuleCat R)) (x : T) :
    Cocone ((OpenNhds.inclusion x).op ⋙ tensorPresheaf P Q) :=
  ((curriedTensor (ModuleCat R)).mapCocone₂
    (colimit.cocone ((OpenNhds.inclusion x).op ⋙ P))
    (colimit.cocone ((OpenNhds.inclusion x).op ⋙ Q))).whisker
      (Functor.diag (OpenNhds x)ᵒᵖ)

private def tensorCoconeIsColimit (P Q : T.Presheaf (ModuleCat R)) (x : T) :
    IsColimit (tensorCocone P Q x) := by
  let J := (OpenNhds x)ᵒᵖ
  let P' := (OpenNhds.inclusion x).op ⋙ P
  let Q' := (OpenNhds.inclusion x).op ⋙ Q
  let B := curriedTensor (ModuleCat R)
  haveI : IsFiltered J := inferInstanceAs (IsFiltered (OpenNhds x)ᵒᵖ)
  letI : (Functor.diag J).Final := IsFilteredOrEmpty.isSiftedOrEmpty
  let h := isColimitOfPreserves₂ B (colimit.isColimit P') (colimit.isColimit Q')
  exact (Functor.Final.isColimitWhiskerEquiv (Functor.diag J) _).symm h

/-- The fixed-ring form of the tensor stalk comparison. -/
def iso (P Q : T.Presheaf (ModuleCat R)) (x : T) :
    (tensorPresheaf P Q).stalk x ≅ (P.stalk x) ⊗ (Q.stalk x) :=
  (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ tensorPresheaf P Q)).coconePointUniqueUpToIso
    (tensorCoconeIsColimit P Q x)

/-- The comparison sends a germ of a pure tensor to the tensor of the two germs. -/
theorem iso_hom_germ_tmul (P Q : T.Presheaf (ModuleCat R)) (x : T) (U : Opens T)
    (hx : x ∈ U) (a : P.obj (op U)) (b : Q.obj (op U)) :
    (iso P Q x).hom ((tensorPresheaf P Q).germ U x hx (a ⊗ₜ[R] b)) =
      (P.germ U x hx a) ⊗ₜ[R] (Q.germ U x hx b) := by
  let h := colimit.isColimit ((OpenNhds.inclusion x).op ⋙ tensorPresheaf P Q)
  have eq := h.comp_coconePointUniqueUpToIso_hom (tensorCoconeIsColimit P Q x)
    (op ⟨U,hx⟩)
  have v := ConcreteCategory.congr_hom eq (a ⊗ₜ[R] b)
  change (iso P Q x).hom ((tensorPresheaf P Q).germ U x hx (a ⊗ₜ[R] b)) =
    ((P.germ U x hx ▷ Q.obj (op U)) ≫ (P.stalk x ◁ Q.germ U x hx)) (a ⊗ₜ[R] b) at v
  simpa only [← tensorHom_def, ModuleCat.MonoidalCategory.tensorHom_tmul] using v

end CodexAIGC.ModuleTensorStalk

#print axioms CodexAIGC.ModuleTensorStalk.iso_hom_germ_tmul
