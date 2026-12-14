import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.CategoryTheory.Sites.ConstantSheaf

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.ConstantCoefficientSplitting
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
  MixedHodge.PetersSteenbrink.Ch04

def restrictionConstantIso (T : TopCat) :
    (restrict T (algebraMap ℚ ℂ)).obj (constantSheaf ℂ T) ≅
      (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj
        ((ModuleCat.restrictScalars (algebraMap ℚ ℂ)).obj (ModuleCat.of ℂ ℂ)) :=
  (constantCommuteCompose (Opens.grothendieckTopology T)
    (ModuleCat.restrictScalars (algebraMap ℚ ℂ))).app (ModuleCat.of ℂ ℂ)

theorem restrictionConstantIso_unit (T : TopCat) :
    Functor.whiskerRight (constantSectionUnit ℂ T)
        (ModuleCat.restrictScalars (algebraMap ℚ ℂ)) ≫
      (restrictionConstantIso T).hom.hom =
    (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℚ)).unit.app
      ((Functor.const (Opens T)ᵒᵖ).obj
        ((ModuleCat.restrictScalars (algebraMap ℚ ℂ)).obj (ModuleCat.of ℂ ℂ))) := by
  let J := Opens.grothendieckTopology T
  let U := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let P := (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of ℂ ℂ)
  change Functor.whiskerRight (toSheafify J P) U ≫
    ((sheafifyComposeIso J U P).inv ≫
      sheafifyMap J (Functor.constComp (Opens T)ᵒᵖ (ModuleCat.of ℂ ℂ) U).hom) = _
  rw [← Category.assoc,sheafComposeIso_inv_fac]
  rw [← toSheafify_naturality]
  apply NatTrans.ext
  funext V
  exact Category.id_comp _

def inclusion : ModuleCat.of ℚ ℚ ⟶
    (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).obj (ModuleCat.of ℂ ℂ) :=
  ModuleCat.ofHom (Algebra.linearMap ℚ ℂ)

theorem coefficient_comp_iso (T : TopCat) :
    constantCoefficient T (algebraMap ℚ ℂ) ≫ (restrictionConstantIso T).hom =
      (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).map inclusion := by
  let J := Opens.grothendieckTopology T
  let U := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let ci := (Functor.const (Opens T)ᵒᵖ).map inclusion
  have hc : constantSectionUnit ℚ T ≫ (constantCoefficient T (algebraMap ℚ ℂ)).hom =
      ci ≫ Functor.whiskerRight (constantSectionUnit ℂ T) U := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    exact (Classical.choose_spec (exists_constantCoefficient T (algebraMap ℚ ℂ))).1 V.unop q
  let E := (sheafificationAdjunction J (ModuleCat ℚ)).homEquiv
    ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of ℚ ℚ))
    ((CategoryTheory.constantSheaf J (ModuleCat ℚ)).obj (U.obj (ModuleCat.of ℂ ℂ)))
  apply E.injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  change constantSectionUnit ℚ T ≫
      ((constantCoefficient T (algebraMap ℚ ℂ)).hom ≫ (restrictionConstantIso T).hom.hom) =
    constantSectionUnit ℚ T ≫ ((CategoryTheory.constantSheaf J (ModuleCat ℚ)).map inclusion).hom
  rw [← Category.assoc,hc,Category.assoc,restrictionConstantIso_unit]
  exact (sheafificationAdjunction J (ModuleCat ℚ)).unit.naturality ci

theorem exists_retraction (T : TopCat) :
    ∃ r : (restrict T (algebraMap ℚ ℂ)).obj (constantSheaf ℂ T) ⟶ constantSheaf ℚ T,
      constantCoefficient T (algebraMap ℚ ℂ) ≫ r = 𝟙 _ := by
  obtain ⟨rho,hr⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  let F := CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)
  let r := (restrictionConstantIso T).hom ≫ F.map (ModuleCat.ofHom rho)
  refine ⟨r,?_⟩
  change (constantCoefficient T (algebraMap ℚ ℂ) ≫ (restrictionConstantIso T).hom) ≫
    F.map (ModuleCat.ofHom rho) = _
  rw [coefficient_comp_iso,← F.map_comp]
  have h : inclusion ≫ ModuleCat.ofHom rho = 𝟙 _ := by
    apply ModuleCat.hom_ext
    exact hr
  rw [h,F.map_id]
  rfl

end CodexAIGC.ConstantCoefficientSplitting
