import CodexAIGCPetersSteenbrinkCh04TopologicalCohomologyCore
import CodexAIGCOpenSectionsComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.NestedOpenRestriction
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

def map (A : ModuleSheaf R S) :
    (TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)).obj
        ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').homEquiv A _).symm
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) V.inclusion').unit.app A)

theorem unit_map (A : ModuleSheaf R S) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').unit.app A ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) O.inclusion').map (map R h A) =
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) V.inclusion').unit.app A := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion'
  exact (adj.homEquiv_unit A _ (map R h A)).symm.trans ((adj.homEquiv A _).apply_symm_apply _)

theorem naturality {A B : ModuleSheaf R S} (u : A ⟶ B) :
    (TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').map u ≫ map R h B =
      map R h A ≫ (TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)).map
        ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').map u) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion'
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_left,a.homEquiv_naturality_right]
  change u ≫ (a.homEquiv B _) (map R h B) = (a.homEquiv A _) (map R h A) ≫ _
  change u ≫ (a.homEquiv B _) ((a.homEquiv B _).symm _) =
    (a.homEquiv A _) ((a.homEquiv A _).symm _) ≫ _
  simp only [Equiv.apply_symm_apply]
  exact (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) V.inclusion').unit.naturality u

end CodexAIGC.NestedOpenRestriction
