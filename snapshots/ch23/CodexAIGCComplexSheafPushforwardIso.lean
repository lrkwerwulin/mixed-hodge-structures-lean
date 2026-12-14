import CodexAIGCPetersSteenbrinkCh04LogarithmicModels

/-! The two actual cochain models of the same termwise sheaf pushforward. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.HolomorphicPullbackComplex
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

abbrev push {S T : TopCat} (g : S ⟶ T) : ModuleSheaf ℂ S ⥤ ModuleSheaf ℂ T :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) g

instance push_zero {S T : TopCat} (g : S ⟶ T) : (push g).PreservesZeroMorphisms where
  map_zero _ _ := rfl

def mappedIso {S T : TopCat} (g : S ⟶ T) (C : CochainComplex (ModuleSheaf ℂ S) ℤ) :
    directImageComplex ℂ g C ≅
      ((push g).mapHomologicalComplex (.up ℤ)).obj C :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have h : i+1=j := hij
    subst j
    simp [directImageComplex,CochainComplex.of.d])

end CodexAIGC.HolomorphicPullbackComplex
