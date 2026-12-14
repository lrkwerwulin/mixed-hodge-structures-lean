import CodexAIGCStacksClopenModule
import Mathlib.Topology.Sheaves.Limits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u v w
namespace CodexAIGC.ModuleSheafProductDecomposition
variable (R : Type u) [Ring R]

theorem bijective_map_pi_lift_iff {C : Type v} [Category.{w} C]
    (H : C ⥤ ModuleCat.{u} R) {ι : Type} {A : C} (B : ι → C)
    [HasProduct B] [PreservesLimit (Discrete.functor B) H] (g : ∀ i, A ⟶ B i) :
    Function.Bijective (H.map (Pi.lift g)) ↔
      Function.Bijective (fun x : H.obj A => fun i => H.map (g i) x) := by
  let e := PreservesProduct.iso H B ≪≫ ModuleCat.piIsoPi (fun i => H.obj (B i))
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e.hom
  have hcomp : ∀ x : H.obj A, e.hom (H.map (Pi.lift g) x) = fun i => H.map (g i) x := by
    intro x
    funext i
    change ((ModuleCat.piIsoPi (fun j => H.obj (B j))).hom
      ((PreservesProduct.iso H B).hom (H.map (Pi.lift g) x))) i = _
    have hp := ConcreteCategory.congr_hom
      (ModuleCat.piIsoPi_hom_ker_subtype (fun j => H.obj (B j)) i)
      ((PreservesProduct.iso H B).hom (H.map (Pi.lift g) x))
    change ((ModuleCat.piIsoPi (fun j => H.obj (B j))).hom
      ((PreservesProduct.iso H B).hom (H.map (Pi.lift g) x))) i =
      (Pi.π (fun j => H.obj (B j)) i)
        ((PreservesProduct.iso H B).hom (H.map (Pi.lift g) x)) at hp
    rw [hp]
    rw [← ConcreteCategory.comp_apply,PreservesProduct.iso_hom,piComparison_comp_π,
      ← ConcreteCategory.comp_apply,← H.map_comp,Pi.lift_π]
  rw [← he.of_comp_iff' (H.map (Pi.lift g))]
  exact iff_of_eq (congrArg Function.Bijective (funext hcomp))

theorem isIso_pi_lift {X : TopCat.{u}} {ι : Type} [Finite ι]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (G : ι → TopCat.Sheaf (ModuleCat.{u} R) X)
    (φ : ∀ i, F ⟶ G i)
    (h : ∀ W : Opens X, Function.Bijective
      (fun x : F.obj.obj (op W) => fun i => (φ i).hom.app (op W) x)) :
    IsIso (Pi.lift φ) := by
  have : IsIso ((TopCat.Sheaf.forget (ModuleCat.{u} R) X).map (Pi.lift φ)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun W => ?_
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    letI : PreservesLimitsOfShape (Discrete ι)
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj W) :=
      evaluation_preservesLimitsOfShape W
    letI : PreservesLimit (Discrete.functor G)
        (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
          (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj W) :=
      comp_preservesLimit (TopCat.Sheaf.forget (ModuleCat.{u} R) X)
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj W)
    exact (bijective_map_pi_lift_iff R
      (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
        (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj W) G φ).2 (h W.unop)
  exact isIso_of_reflects_iso _ (TopCat.Sheaf.forget (ModuleCat.{u} R) X)

theorem clopen_iso {X : TopCat.{u}} {ι : Type} [Finite ι]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (U : ι → Opens X)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hcov : (⨆ i,U i)=⊤)
    (G : ι → TopCat.Sheaf (ModuleCat.{u} R) X) (φ : ∀ i,F ⟶ G i)
    (hG : ∀ i (W : Opens X), Function.Bijective
      ((G i).obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op))
    (hφ : ∀ i (W : Opens X), W ≤ U i → Function.Bijective ((φ i).hom.app (op W))) :
    IsIso (Pi.lift φ) :=
  isIso_pi_lift R F G φ (Stacks.ClopenModule.bijective_sections R F U hdisj hcov G φ hG hφ)

end CodexAIGC.ModuleSheafProductDecomposition
