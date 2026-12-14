import CodexAIGCResolvedLogFaceCoherence20261130
import CodexAIGCDerivedNativeAugmentationNaturality20261130

/- Original section: CodexAIGCPetersSteenbrinkCh05Sec03DerivedNativeFaces.lean -/
/-!
# Actual Godement-derived native faces for Definition 5.32

Peters--Steenbrink, Definition 5.32 (printed p. 125), applies derived
augmentation pushforward to each logarithmic level.  Appendix B, formula
(B--19), realizes this as ordinary pushforward after the total Godement
resolution.  Here the native endpoint at level q is literally
epsilon_q* Gtot(logarithmicDeRham D_q), using the project's existing
godementDerivedPushFunctor, rather than epsilon_q* logarithmicDeRham D_q.

Every coface is fixed by the existing logarithmic pullback, the specified
cross-space total-Godement comparison, and the augmentation equality.
The canonical Godement augmentation connects these objects to the previous
ordinary native levels.  This constructs the resolved native endpoint;
it does not construct the remaining vertices of hodgeDeRhamBeta, a strict
PseudoMorphism.Hom for that original zigzag, filtered quasi-isomorphisms,
or a mixed Hodge complex after semisimplicial totalization.

The source-level logarithmic existence obligations and any unresolved
foundational dependencies remain inherited. The three geometric proofs
below are supplied by the independent coherence modules.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04


namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)


/-- Identity coherence for these specified resolved cofaces.  The
statement uses the actual logarithmic pullback and total comparison. -/
@[simp]
theorem derivedNativeFace_id (q : SemiSimplexCategory) :
    G.derivedNativeFace (𝟙 q) = 𝟙 _ := by
  exact G.derivedNativeFace_id_from_specification q

/-- Composition coherence for these specified resolved cofaces. -/
theorem derivedNativeFace_comp {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    G.derivedNativeFace (f ≫ g) = G.derivedNativeFace f ≫ G.derivedNativeFace g := by
  exact G.derivedNativeFace_comp_from_specification f g

/-- The old geometric coface and the resolved coface commute with the
specified endpoint augmentations.  This is a strict square furnished by
the functorial total-Godement augmentation, not by a chosen comparison
map unique only up to homotopy. -/
@[reassoc]
theorem nativeToDerived_naturality {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.nativeFace f ≫ (L.level r).nativeToDerived =
      (L.level q).nativeToDerived ≫ G.derivedNativeFace f := by
  exact G.nativeToDerived_naturality_proved f

/-- The derived native level diagram with the previously fixed cofaces. -/
def derivedNativeCochains : SemiSimplexCategory ⥤
    CochainComplex (ModuleSheaf ℂ Y) ℤ where
  obj q := (L.level q).derivedNative
  map f := G.derivedNativeFace f
  map_id q := G.derivedNativeFace_id q
  map_comp f g := G.derivedNativeFace_comp f g

@[simp]
theorem derivedNativeCochains_map {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.derivedNativeCochains.map f = G.derivedNativeFace f := rfl

/-- The canonical endpoint augmentations form an actual natural
transformation between the old and the resolved native diagrams. -/
def nativeAugmentation : G.nativeCochains ⟶ G.derivedNativeCochains where
  app q := (L.level q).nativeToDerived
  naturality q r f := G.nativeToDerived_naturality f

@[simp]
theorem nativeAugmentation_app (q : SemiSimplexCategory) :
    G.nativeAugmentation.app q = (L.level q).nativeToDerived := rfl

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
