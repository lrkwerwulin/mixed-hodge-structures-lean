import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Sites.Sheafification

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.SheafFactorThroughInclusion

open MixedHodge.NativeModuleSheaves

variable {X : TopCat}

private abbrev adjunction (X : TopCat) :=
  sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat ℂ)

/-- A map from a sheafification into a subsheaf is obtained from a lift on
each original presheaf section. Injectivity makes the lifts linear and natural. -/
theorem exists_of_sections (P : TopCat.Presheaf (ModuleCat ℂ) X)
    {A B : ModuleSheaf ℂ X} (ι : A ⟶ B)
    (f : (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat ℂ)).obj P ⟶ B)
    (hi : ∀ V : (Opens X)ᵒᵖ, Function.Injective (ι.hom.app V).hom)
    (h : ∀ (V : (Opens X)ᵒᵖ) (a : P.obj V),
      ∃ b : A.obj.obj V, (ι.hom.app V).hom b =
        ((((adjunction X).homEquiv P B) f).app V).hom a) :
    ∃ g : (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat ℂ)).obj P ⟶ A,
      g ≫ ι = f := by
  classical
  let adj := adjunction X
  let t := (adj.homEquiv P B) f
  change ∀ (V : (Opens X)ᵒᵖ) (a : P.obj V), ∃ b : A.obj.obj V,
    (ι.hom.app V).hom b = (t.app V).hom a at h
  choose b hb using h
  let L (V : (Opens X)ᵒᵖ) : P.obj V →ₗ[ℂ] A.obj.obj V :=
    { toFun := b V
      map_add' := by
        intro a a'
        apply hi V
        simp only [hb, map_add]
      map_smul' := by
        intro c a
        change b V (c • a) = c • b V a
        apply hi V
        simp only [hb, map_smul] }
  let u : P ⟶ A.obj :=
    { app := fun V => ModuleCat.ofHom (L V)
      naturality := by
        intro V W k
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        change b W ((P.map k).hom a) = (A.obj.map k).hom (b V a)
        apply hi W
        have he : (ι.hom.app W).hom ((A.obj.map k).hom (b V a)) =
            (B.obj.map k).hom ((ι.hom.app V).hom (b V a)) :=
          congrArg (fun t => t.hom (b V a)) (ι.hom.naturality k)
        rw [hb W, he, hb V]
        exact congrArg (fun t => t.hom a) (t.naturality k) }
  have hu : u ≫ ι.hom = t := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    exact LinearMap.ext (hb V)
  let g := (adj.homEquiv P A).symm u
  refine ⟨g, ?_⟩
  apply (adj.homEquiv P B).injective
  rw [Adjunction.homEquiv_naturality_right]
  change (adj.homEquiv P A) ((adj.homEquiv P A).symm u) ≫ ι.hom = t
  rw [Equiv.apply_symm_apply]
  exact hu

#print axioms exists_of_sections

end CodexAIGC.SheafFactorThroughInclusion

