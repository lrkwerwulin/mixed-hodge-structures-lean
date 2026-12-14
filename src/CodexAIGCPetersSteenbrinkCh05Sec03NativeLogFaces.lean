import CodexAIGCPetersSteenbrinkCh05Sec03GeometricLogFaces
import CodexAIGCPetersSteenbrinkCh05Sec03FilteredCosimplicial
import CodexAIGCDirectImageComposition
import CodexAIGCDirectImageIdentity
import CodexAIGCLogPullbackBaseCoherence20261130

/-!
# Specified logarithmic cochain faces over the augmentation base

The geometric enhancement fixes a Chapter-IV logarithmic pullback for every
semisimplex arrow. Its pushforward along the target-level augmentation,
followed by the actual direct-image composition isomorphism, gives a map
between the two pre-existing Chapter-V native level complexes.

The maps below are ordinary degreewise direct images. No derived direct
image, filtered Godement comparison, or mixed Hodge complex is asserted.
The identity and composition proofs use the prescribed source pullbacks
and the actual augmentation direct-image comparisons. All maps and
object identifications retain the existing interfaces.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- The functorially mapped complex and the existing Chapter-IV
degreewise direct-image presentation have identical component objects. -/
def mappedDirectImageIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex (ModuleSheaf R S) ℤ) :
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj C ≅
      directImageComplex R f C :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hj : i + 1 = j := hij
    subst j
    simp [directImageComplex, CochainComplex.of.d] <;> rfl)

@[simp] theorem mappedDirectImageIso_hom_f (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex (ModuleSheaf R S) ℤ) (n : ℤ) :
    (mappedDirectImageIso R f C).hom.f n = 𝟙 _ := rfl

@[simp] theorem mappedDirectImageIso_inv_f (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex (ModuleSheaf R S) ℤ) (n : ℤ) :
    (mappedDirectImageIso R f C).inv.f n = 𝟙 _ := rfl

/-- The old native level object is identified with the ordinary direct
image of the actual logarithmic de Rham complex of this compactification. -/
def LogPairLevel.nativeDirectImageIso {Y : TopCat} (L : LogPairLevel Y) :
    L.pushforwardNative ≅ directImageComplex ℂ L.augmentation
      (logarithmicDeRham L.compactification.divisor.analytic) :=
  mappedDirectImageIso ℂ L.augmentation
    (logarithmicDeRham L.compactification.divisor.analytic)

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The specified native face: push forward the actual logarithmic
pullback, compose direct images, and use augmentation compatibility. -/
def nativeFace {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (L.level q).pushforwardNative ⟶ (L.level r).pushforwardNative :=
  (L.level q).nativeDirectImageIso.hom ≫
    directImageComplexMap ℂ (L.level q).augmentation (logPullbackMap (G.logFace f)) ≫
    (CodexAIGC.DirectImageComposition.complexIso ℂ (G.logFace f).map
      (L.level q).augmentation
        (logarithmicDeRham (L.level r).compactification.divisor.analytic)).hom ≫
    eqToHom (congrArg
      (fun a => directImageComplex ℂ a
        (logarithmicDeRham (L.level r).compactification.divisor.analytic))
      (G.logFace_augmentation f)) ≫
    (L.level r).nativeDirectImageIso.inv

/-- The existing face written through the common-base push helper.
The private name keeps the public verification extension independent. -/
private theorem nativeFace_push_formula {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.nativeFace f =
      (L.level q).nativeDirectImageIso.hom ≫
        AugmentedLogPullback.push ℂ (G.logFace f).map
          (L.level q).augmentation (L.level r).augmentation
          (G.logFace_augmentation f) (logPullbackMap (G.logFace f)) ≫
        (L.level r).nativeDirectImageIso.inv := by
  simp only [nativeFace, AugmentedLogPullback.push, Category.assoc]

/-- Identity for the specified geometric logarithmic pullback and
the canonical direct-image identifications. -/
@[simp] theorem nativeFace_id (q : SemiSimplexCategory) :
    G.nativeFace (𝟙 q) = 𝟙 _ := by
  rw [nativeFace_push_formula G, G.pushedLogPullback_identity]
  simp only [Category.id_comp, Iso.hom_inv_id]

/-- Strict composition of the fixed Chapter-IV logarithmic pullbacks
after their actual augmentation direct-image identifications. -/
theorem nativeFace_comp {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    G.nativeFace (f ≫ g) = G.nativeFace f ≫ G.nativeFace g := by
  simp only [nativeFace_push_formula G, G.pushedLogPullback_compose,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The actual semicosimplicial native logarithmic complex. This
constructs its maps from geometric faces on the given level objects. -/
def nativeCochains : SemiSimplexCategory ⥤ CochainComplex (ModuleSheaf ℂ Y) ℤ where
  obj q := (L.level q).pushforwardNative
  map f := G.nativeFace f
  map_id q := G.nativeFace_id q
  map_comp f g := G.nativeFace_comp f g

@[simp] theorem nativeCochains_obj (q : SemiSimplexCategory) :
    G.nativeCochains.obj q = (L.level q).pushforwardNative := rfl

@[simp] theorem nativeCochains_map {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.nativeCochains.map f = G.nativeFace f := rfl

/-- The native term identification is the identity on the existing
level object; its horizontal arrows have already been fixed above. -/
def nativeTermIso (q : SemiSimplexCategory) :
    G.nativeCochains.obj q ≅ (L.level q).pushforwardNative :=
  Iso.refl _

theorem nativeTermIso_naturality {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.nativeCochains.map f ≫ (G.nativeTermIso r).hom =
      (G.nativeTermIso q).hom ≫ G.nativeFace f := by
  simp only [nativeCochains_map, nativeTermIso, Iso.refl_hom,
    Category.comp_id, Category.id_comp]

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
