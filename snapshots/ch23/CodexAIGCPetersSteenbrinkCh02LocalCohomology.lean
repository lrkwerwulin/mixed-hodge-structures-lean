import CodexAIGCPetersSteenbrinkCh02CohomologyWithSupports
import Mathlib.Topology.Sheaves.Functors

/-! The local cohomology sheaves in (II–13) and Lemma 2.39. For the open
complement j: U → X, the left-exact functor on sheaves is ker(id → j_* j^*). -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open NativeModuleSheaves

variable (R : Type) [CommRing R] (X : TopCat) (U : Opens X)

private def openComplementInclusion : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private def supportRestrictionAdjunction :=
  TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) (openComplementInclusion X U)

private def pushPullComplement : ModuleSheaf R X ⥤ ModuleSheaf R X :=
  TopCat.Sheaf.pullback (ModuleCat R) (openComplementInclusion X U) ⋙
    TopCat.Sheaf.pushforward (ModuleCat R) (openComplementInclusion X U)

/-- The subsheaf of sections supported on X minus U, with the actual
restriction map induced by the inverse-image–direct-image adjunction. -/
def sheafSectionsWithSupport : ModuleSheaf R X ⥤ ModuleSheaf R X where
  obj S := kernel ((supportRestrictionAdjunction R X U).unit.app S)
  map f := kernel.map _ _ f ((pushPullComplement R X U).map f)
    ((supportRestrictionAdjunction R X U).unit.naturality f).symm
  map_id S := by
    apply (cancel_mono (kernel.ι ((supportRestrictionAdjunction R X U).unit.app S))).1
    simp
  map_comp {S T V} f g := by
    apply (cancel_mono (kernel.ι ((supportRestrictionAdjunction R X U).unit.app V))).1
    simp [Category.assoc]

instance : (sheafSectionsWithSupport R X U).Additive where
  map_add {S T} f g := by
    apply (cancel_mono (kernel.ι ((supportRestrictionAdjunction R X U).unit.app T))).1
    simp [sheafSectionsWithSupport, Preadditive.add_comp]

/-- The cohomology sheaf H^q_Y(F) of (II–13), calculated in the genuine
Grothendieck abelian category of module sheaves. -/
def localCohomologySheaf (q : ℕ) : ModuleSheaf R X ⥤ ModuleSheaf R X :=
  (sheafSectionsWithSupport R X U).rightDerived q

/-- Edge isomorphism of (II–13), when local cohomology sheaves below c vanish.
The geometric vanishing clause in Lemma 2.39 provides this hypothesis. -/
theorem localCohomologyLowestDegree (S : ModuleSheaf R X) (c : ℕ)
    (h : ∀ q < c, IsZero ((localCohomologySheaf R X U q).obj S)) :
    Nonempty (supportedTermCohomology R X U S 0 (c : ℤ) ≅
      (nativeGlobalSections R X).obj ((localCohomologySheaf R X U c).obj S)) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
