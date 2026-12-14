import CodexAIGCNativeModuleSheafResolutions
import Mathlib.CategoryTheory.Sites.LocallyBijective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.NonemptyOpenSheafificationMono
universe u
variable {R : Type u} [Ring R] {T : TopCat.{u}}
  {F G : (Opens T)ᵒᵖ ⥤ ModuleCat.{u} R} (φ : F ⟶ G)

theorem locallyInjective
    (hφ : ∀ V : Opens T, (V : Set T).Nonempty → Function.Injective (φ.app (op V))) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) φ where
  equalizerSieve_mem {X} x y h := by
    intro z hz
    have he : x = y := hφ X.unop ⟨z,hz⟩ h
    refine ⟨X.unop,𝟙 _,?_,hz⟩
    exact congrArg (fun a => F.map (𝟙 X.unop).op a) he

theorem mono
    (hφ : ∀ V : Opens T, (V : Set T).Nonempty → Function.Injective (φ.app (op V))) :
    Mono ((presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).map φ) := by
  letI : Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) φ :=
    locallyInjective φ hφ
  letI : Sheaf.IsLocallyInjective
      ((presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).map φ) :=
    (Presheaf.isLocallyInjective_presheafToSheaf_map_iff _ φ).mpr inferInstance
  exact Sheaf.mono_of_isLocallyInjective _

end CodexAIGC.NonemptyOpenSheafificationMono
