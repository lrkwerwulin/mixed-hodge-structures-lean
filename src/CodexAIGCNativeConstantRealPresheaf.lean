import CodexAIGCLocalLocallyConstantStalkIso
import CodexAIGCNativeModuleSheafResolutions
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! The genuine constant real coefficient presheaf maps to the actual
locally constant presheaf by constant sections. This map is locally bijective. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E]

def nativeConstantRealPresheaf : TopCat.Presheaf (ModuleCat.{u} ℝ) (TopCat.of E) :=
  (CategoryTheory.Functor.const (Opens E)ᵒᵖ).obj (ModuleCat.of ℝ (ULift.{u} ℝ))

def nativeConstantRealToLocallyConstant :
    nativeConstantRealPresheaf (E := E) ⟶ locallyConstantRealPresheaf (E := E) where
  app U := ModuleCat.ofHom (locallyConstantCoefficientSection U.unop)
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply LocallyConstant.ext
    intro x
    rfl

instance nativeConstantRealToLocallyConstant_isLocallyInjective :
    CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology E)
      (nativeConstantRealToLocallyConstant (E := E)) where
  equalizerSieve_mem {U} a b h := by
    intro x hx
    have hab : a = b := by
      apply ULift.ext
      exact congrArg (fun f : LocallyConstant U.unop ℝ => f ⟨x, hx⟩) h
    refine ⟨U.unop, 𝟙 U.unop, ?_, hx⟩
    change a = b
    exact hab

instance nativeConstantRealToLocallyConstant_isLocallySurjective :
    CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology E)
      (nativeConstantRealToLocallyConstant (E := E)) where
  imageSieve_mem {U} s := by
    let f : LocallyConstant U ℝ := s
    intro x hx
    obtain ⟨V, hVU, hxV, he⟩ := locallyConstant_constant_neighborhood U f x hx
    refine ⟨V, homOfLE hVU, ?_, hxV⟩
    change ∃ c : ULift.{u} ℝ,
      locallyConstantCoefficientSection V c = locallyConstantRestriction hVU f
    exact ⟨ULift.up (f ⟨x, hx⟩), he.symm⟩

end CodexAIGC.MixedHodge.LocalDifferentialForms
