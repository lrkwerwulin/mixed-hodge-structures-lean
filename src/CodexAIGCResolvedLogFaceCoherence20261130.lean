import CodexAIGCLogPullbackBaseCoherence20261130
import CodexAIGCResolvedNativeData20261130

/-!
# Identity and composition of the actual resolved logarithmic faces

The proofs use the specified totalMap identity, composition and
naturality theorems. The source-level analytic logarithmic existence
obligations remain inherited by the concrete logarithmic face maps.

The construction first works with the literal mapHomologicalComplex model,
then transports by the original mappedDirectImageIso. No equation is
reflected through spatial pushforward. The final theorems do not use the
old derivedNativeFace_id or derivedNativeFace_comp declarations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge
open NativeModuleSheaves
open PetersSteenbrink.Ch04

namespace ResolvedDirectImage

/-- Resolve a specified map written in the literal mapped-complex
presentation used by the native Godement direct-image comparison. -/
def mappedPullback (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    (u : K ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj L) :
    (NativeGodement.totalResolutionFunctor R T).obj K ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj
        ((NativeGodement.totalResolutionFunctor R S).obj L) :=
  (NativeGodement.totalResolutionFunctor R T).map u ≫
    NativeGodement.DirectImageComparison.totalMap R f L

theorem mappedPullback_identity (R : Type) [CommRing R] (T : TopCat)
    (K : CochainComplex (ModuleSheaf R T) ℤ) :
    mappedPullback R (𝟙 T) (𝟙 K) =
      𝟙 ((NativeGodement.totalResolutionFunctor R T).obj K) := by
  dsimp only [mappedPullback]
  rw [NativeGodement.DirectImageComparison.totalMap_id]
  change (NativeGodement.totalResolutionFunctor R T).map (𝟙 K) ≫
    𝟙 ((NativeGodement.totalResolutionFunctor R T).obj K) =
      𝟙 ((NativeGodement.totalResolutionFunctor R T).obj K)
  exact (Category.comp_id
    ((NativeGodement.totalResolutionFunctor R T).map (𝟙 K))).trans
      ((NativeGodement.totalResolutionFunctor R T).map_id K)

/-- The raw composition calculation is exactly functoriality of Gtot,
composition of the fixed total comparison, and its naturality in v. -/
theorem mappedPullback_compose (R : Type) [CommRing R] {S T U : TopCat}
    (f : S ⟶ T) (g : U ⟶ S)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    {M : CochainComplex (ModuleSheaf R U) ℤ}
    (u : K ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj L)
    (v : L ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (.up ℤ)).obj M) :
    mappedPullback R (g ≫ f)
      (u ≫ ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex
        (.up ℤ)).map v) =
      mappedPullback R f u ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex
          (.up ℤ)).map (mappedPullback R g v) := by
  dsimp only [mappedPullback]
  rw [Functor.map_comp, NativeGodement.DirectImageComparison.totalMap_comp R g f M]
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg
      (fun w => (NativeGodement.totalResolutionFunctor R T).map u ≫ w ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex
          (.up ℤ)).map (NativeGodement.DirectImageComparison.totalMap R g M))
      (NativeGodement.DirectImageComparison.totalMap_naturality R f v)

/-- The original pullback, normalized back to the literal mapped model,
is precisely mappedPullback on the normalized original source map. -/
theorem pullback_to_mapped (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    (u : K ⟶ directImageComplex R f L) :
    pullback R f u ≫
        (mappedDirectImageIso R f
          ((NativeGodement.totalResolutionFunctor R S).obj L)).inv =
      mappedPullback R f (u ≫ (mappedDirectImageIso R f L).inv) := by
  simp only [pullback, mappedPullback, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem identity_to_mapped (R : Type) [CommRing R] (T : TopCat)
    (K : CochainComplex (ModuleSheaf R T) ℤ) :
    (CodexAIGC.DirectImageIdentity.complexIso R T K).inv ≫
      (mappedDirectImageIso R (𝟙 T) K).inv = 𝟙 K := by
  apply HomologicalComplex.hom_ext
  intro n
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

/-- Normalizing an actual cross-space composite yields the literal
mapped-complex composite. Each comparison has identity components. -/
theorem composite_to_mapped (R : Type) [CommRing R] {S T U : TopCat}
    (f : S ⟶ T) (g : U ⟶ S)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    {M : CochainComplex (ModuleSheaf R U) ℤ}
    (u : K ⟶ directImageComplex R f L)
    (v : L ⟶ directImageComplex R g M) :
    (u ≫ directImageComplexMap R f v ≫
        (CodexAIGC.DirectImageComposition.complexIso R g f M).hom) ≫
      (mappedDirectImageIso R (g ≫ f) M).inv =
    (u ≫ (mappedDirectImageIso R f L).inv) ≫
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
        (v ≫ (mappedDirectImageIso R g M).inv) := by
  apply HomologicalComplex.hom_ext
  intro n
  change (u.f n ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map (v.f n) ≫ 𝟙 _) ≫
      𝟙 _ = (u.f n ≫ 𝟙 _) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map (v.f n ≫ 𝟙 _)
  simp only [Category.comp_id]

/-- Strict identity for the actual ResolvedDirectImage.pullback. -/
theorem pullback_identity (R : Type) [CommRing R] (T : TopCat)
    (K : CochainComplex (ModuleSheaf R T) ℤ) :
    pullback R (𝟙 T) (CodexAIGC.DirectImageIdentity.complexIso R T K).inv =
      (CodexAIGC.DirectImageIdentity.complexIso R T
        ((NativeGodement.totalResolutionFunctor R T).obj K)).inv := by
  apply (cancel_mono (mappedDirectImageIso R (𝟙 T)
    ((NativeGodement.totalResolutionFunctor R T).obj K)).inv).1
  calc
    _ = mappedPullback R (𝟙 T)
        ((CodexAIGC.DirectImageIdentity.complexIso R T K).inv ≫
          (mappedDirectImageIso R (𝟙 T) K).inv) :=
      pullback_to_mapped R (𝟙 T) _
    _ = 𝟙 ((NativeGodement.totalResolutionFunctor R T).obj K) := by
      rw [identity_to_mapped]
      exact mappedPullback_identity R T K
    _ = _ := (identity_to_mapped R T
      ((NativeGodement.totalResolutionFunctor R T).obj K)).symm

/-- Strict composition for the actual ResolvedDirectImage.pullback,
including the original direct-image presentation isomorphisms. -/
theorem pullback_compose (R : Type) [CommRing R] {S T U : TopCat}
    (f : S ⟶ T) (g : U ⟶ S)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    {M : CochainComplex (ModuleSheaf R U) ℤ}
    (u : K ⟶ directImageComplex R f L)
    (v : L ⟶ directImageComplex R g M) :
    pullback R (g ≫ f)
      (u ≫ directImageComplexMap R f v ≫
        (CodexAIGC.DirectImageComposition.complexIso R g f M).hom) =
    pullback R f u ≫ directImageComplexMap R f (pullback R g v) ≫
      (CodexAIGC.DirectImageComposition.complexIso R g f
        ((NativeGodement.totalResolutionFunctor R U).obj M)).hom := by
  apply (cancel_mono (mappedDirectImageIso R (g ≫ f)
    ((NativeGodement.totalResolutionFunctor R U).obj M)).inv).1
  calc
    _ = mappedPullback R f (u ≫ (mappedDirectImageIso R f L).inv) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
          (mappedPullback R g (v ≫ (mappedDirectImageIso R g M).inv)) := by
      rw [pullback_to_mapped, composite_to_mapped R f g u v,
        mappedPullback_compose]
    _ = (pullback R f u ≫
          (mappedDirectImageIso R f
            ((NativeGodement.totalResolutionFunctor R S).obj L)).inv) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
          (pullback R g v ≫
            (mappedDirectImageIso R g
              ((NativeGodement.totalResolutionFunctor R U).obj M)).inv) := by
      rw [pullback_to_mapped R f u, pullback_to_mapped R g v]
    _ = _ := (composite_to_mapped R f g (pullback R f u) (pullback R g v)).symm

end ResolvedDirectImage

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- This is literally the existing definition, expressed through the
common-base helper used for the old ordinary native faces. -/
theorem derivedNativeFace_eq_pushedResolved {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.derivedNativeFace f =
      AugmentedLogPullback.push ℂ (G.logFace f).map
        (L.level q).augmentation (L.level r).augmentation
        (G.logFace_augmentation f)
        (ResolvedDirectImage.pullback ℂ (G.logFace f).map
          (logPullbackMap (G.logFace f))) := rfl

/-- Identity of the specified resolved cofaces, from source-level
logarithmic identity and the fixed total Godement comparison. -/
theorem derivedNativeFace_id_from_specification (q : SemiSimplexCategory) :
    G.derivedNativeFace (𝟙 q) = 𝟙 _ := by
  rw [derivedNativeFace_eq_pushedResolved]
  have aux (P : CompactLogPairMap (L.level q).compactification
      (L.level q).compactification)
      (hP : P = CompactLogPairMap.identity (L.level q).compactification)
      (ha : P.map ≫ (L.level q).augmentation = (L.level q).augmentation) :
      AugmentedLogPullback.push ℂ P.map
        (L.level q).augmentation (L.level q).augmentation ha
        (ResolvedDirectImage.pullback ℂ P.map (logPullbackMap P)) = 𝟙 _ := by
    subst P
    rw [LogPullbackCoherence.chain_identity]
    change AugmentedLogPullback.push ℂ (𝟙 _)
      (L.level q).augmentation (L.level q).augmentation ha
      (ResolvedDirectImage.pullback ℂ (𝟙 _)
        (CodexAIGC.DirectImageIdentity.complexIso ℂ _
          (logarithmicDeRham (L.level q).compactification.divisor.analytic)).inv) = 𝟙 _
    rw [ResolvedDirectImage.pullback_identity]
    exact AugmentedLogPullback.push_identity ℂ (L.level q).augmentation
        ((NativeGodement.totalResolutionFunctor ℂ
          (L.level q).compactification.ambient.analytic.space).obj
            (logarithmicDeRham (L.level q).compactification.divisor.analytic)) ha
  exact aux (G.logFace (𝟙 q)) (G.logFace_identity q) (G.logFace_augmentation (𝟙 q))

/-- Composition of the specified resolved cofaces. This argument
uses totalMap_comp/naturality without using either
derivedNativeFace_comp or ordinary nativeFace_comp. -/
theorem derivedNativeFace_comp_from_specification {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    G.derivedNativeFace (f ≫ g) = G.derivedNativeFace f ≫ G.derivedNativeFace g := by
  simp only [derivedNativeFace_eq_pushedResolved]
  have aux (P : CompactLogPairMap (L.level q).compactification
      (L.level s).compactification)
      (hP : P = CompactLogPairMap.compose (G.logFace f) (G.logFace g))
      (ha : P.map ≫ (L.level q).augmentation = (L.level s).augmentation) :
      AugmentedLogPullback.push ℂ P.map
        (L.level q).augmentation (L.level s).augmentation ha
        (ResolvedDirectImage.pullback ℂ P.map (logPullbackMap P)) =
      AugmentedLogPullback.push ℂ (G.logFace f).map
        (L.level q).augmentation (L.level r).augmentation
        (G.logFace_augmentation f)
        (ResolvedDirectImage.pullback ℂ (G.logFace f).map
          (logPullbackMap (G.logFace f))) ≫
      AugmentedLogPullback.push ℂ (G.logFace g).map
        (L.level r).augmentation (L.level s).augmentation
        (G.logFace_augmentation g)
        (ResolvedDirectImage.pullback ℂ (G.logFace g).map
          (logPullbackMap (G.logFace g))) := by
    subst P
    rw [LogPullbackCoherence.chain_compose]
    change AugmentedLogPullback.push ℂ ((G.logFace g).map ≫ (G.logFace f).map)
      (L.level q).augmentation (L.level s).augmentation ha
      (ResolvedDirectImage.pullback ℂ ((G.logFace g).map ≫ (G.logFace f).map)
        (logPullbackMap (G.logFace f) ≫
          directImageComplexMap ℂ (G.logFace f).map (logPullbackMap (G.logFace g)) ≫
          (CodexAIGC.DirectImageComposition.complexIso ℂ (G.logFace g).map
            (G.logFace f).map
            (logarithmicDeRham (L.level s).compactification.divisor.analytic)).hom)) = _
    rw [ResolvedDirectImage.pullback_compose]
    exact AugmentedLogPullback.push_compose ℂ (G.logFace f).map (G.logFace g).map
        (L.level q).augmentation (L.level r).augmentation (L.level s).augmentation
        (G.logFace_augmentation f) (G.logFace_augmentation g) ha
        (ResolvedDirectImage.pullback ℂ (G.logFace f).map
          (logPullbackMap (G.logFace f)))
        (ResolvedDirectImage.pullback ℂ (G.logFace g).map
          (logPullbackMap (G.logFace g)))
  exact aux (G.logFace (f ≫ g)) (G.logFace_compose f g)
    (G.logFace_augmentation (f ≫ g))

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
