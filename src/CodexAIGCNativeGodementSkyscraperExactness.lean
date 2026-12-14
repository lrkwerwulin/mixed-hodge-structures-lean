import Mathlib.CategoryTheory.Whiskering
import CodexAIGCNativeGodementAdditiveFunctors
import CodexAIGCNativeModuleDerivedGlobalSections
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Actual: native skyscraper functors preserve actual epimorphisms
and kernels, hence homology. Their actual global sections are naturally
isomorphic to the original module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

/-- Every open-section component of an epic module map remains epic under
actual skyscraper extension. This is stronger than sheaf epimorphy. -/
theorem skyscraper_map_app_epi (x : X) {A B : ModuleCat.{u} R}
    (f : A ⟶ B) [Epi f] (U : (Opens X)ᵒᵖ) :
    Epi (((skyscraperSheafFunctor (C := ModuleCat.{u} R) x).map f).hom.app U) := by
  by_cases h : x ∈ U.unop
  · change Epi (if h' : x ∈ U.unop then
      eqToHom (if_pos h') ≫ f ≫ eqToHom (if_pos h').symm
      else ((if_neg h').symm.ndrec terminalIsTerminal).from _)
    rw [dif_pos h]
    infer_instance
  · have hz : IsZero (((skyscraperSheafFunctor (C := ModuleCat.{u} R) x).obj B).obj.obj U) := by
      change IsZero (if x ∈ U.unop then B else terminal (ModuleCat.{u} R))
      rw [if_neg h]
      exact terminalIsTerminal.isZero
    exact hz.epi _

instance skyscraper_preservesEpimorphisms (x : X) :
    (skyscraperSheafFunctor (C := ModuleCat.{u} R) x).PreservesEpimorphisms where
  preserves {A B} f hf := by
    letI := hf
    apply (TopCat.Sheaf.forget (ModuleCat.{u} R) X).epi_of_epi_map
    exact (NatTrans.epi_iff_epi_app _).mpr (fun U => skyscraper_map_app_epi R X x f U)

instance skyscraper_preservesHomology (x : X) :
    (skyscraperSheafFunctor (C := ModuleCat.{u} R) x).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

def skyscraperWholeSectionsIso (x : X) :
    skyscraperSheafFunctor (C := ModuleCat.{u} R) x ⋙
      (CategoryTheory.sheafSections (Opens.grothendieckTopology X)
        (ModuleCat.{u} R)).obj (op (⊤ : Opens X)) ≅ 𝟭 (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun A => eqToIso (by
      change (if x ∈ (⊤ : Opens X) then A else terminal (ModuleCat.{u} R)) = A
      simp))
    (by
      intro A B f
      change (SkyscraperPresheafFunctor.map' x f).app (op ⊤) ≫ _ = _ ≫ f
      simp [SkyscraperPresheafFunctor.map'_app])

def skyscraperGlobalSectionsIso (x : X) :
    skyscraperSheafFunctor (C := ModuleCat.{u} R) x ⋙
      NativeModuleSheaves.nativeGlobalSections R X ≅ 𝟭 (ModuleCat.{u} R) :=
  Functor.isoWhiskerLeft (skyscraperSheafFunctor (C := ModuleCat.{u} R) x)
    (CategoryTheory.Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
      (ModuleCat.{u} R) isTerminalTop) ≪≫ skyscraperWholeSectionsIso R X x

end CodexAIGC.MixedHodge.NativeGodement

