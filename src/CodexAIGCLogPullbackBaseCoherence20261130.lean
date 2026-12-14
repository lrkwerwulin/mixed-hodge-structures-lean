import CodexAIGCLogPullbackChainCoherence20261130
import CodexAIGCPetersSteenbrinkCh05Sec03GeometricLogFaces

/-!
# Augmentation pushforward of specified logarithmic pullbacks

Candidate, not yet compiled. This supporting module deliberately does not
import NativeLogFaces. It can therefore be imported there when replacing
its existing identity/composition proof bodies without an import cycle.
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

namespace AugmentedLogPullback

/-- Push a specified cross-space chain map to the common augmentation
base, using the actual composition isomorphism and augmentation equality. -/
def push (R : Type) [CommRing R] {S T B : TopCat}
    (f : S ⟶ T) (a : T ⟶ B) (b : S ⟶ B) (h : f ≫ a = b)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    (u : K ⟶ directImageComplex R f L) :
    directImageComplex R a K ⟶ directImageComplex R b L :=
  directImageComplexMap R a u ≫
    (CodexAIGC.DirectImageComposition.complexIso R f a L).hom ≫
    eqToHom (congrArg (fun c => directImageComplex R c L) h)

/-- The specified identity direct-image comparison becomes the identity
after pushing to the common base. No faithfulness hypothesis is used. -/
theorem push_identity (R : Type) [CommRing R] {T B : TopCat}
    (a : T ⟶ B) (K : CochainComplex (ModuleSheaf R T) ℤ)
    (h : (𝟙 T) ≫ a = a) :
    push R (𝟙 T) a a h
      (CodexAIGC.DirectImageIdentity.complexIso R T K).inv = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  change (TopCat.Sheaf.pushforward (ModuleCat R) a).map (𝟙 (K.X n)) ≫
    𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simpa only [Category.comp_id] using
    (TopCat.Sheaf.pushforward (ModuleCat R) a).map_id (K.X n)

/-- Pushing the prescribed cross-space composite equals the composite
over the common base. Only the actual augmentation equations are inputs. -/
theorem push_compose (R : Type) [CommRing R] {S T U B : TopCat}
    (f : S ⟶ T) (g : U ⟶ S)
    (a : T ⟶ B) (b : S ⟶ B) (c : U ⟶ B)
    (hf : f ≫ a = b) (hg : g ≫ b = c) (hgf : (g ≫ f) ≫ a = c)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    {M : CochainComplex (ModuleSheaf R U) ℤ}
    (u : K ⟶ directImageComplex R f L)
    (v : L ⟶ directImageComplex R g M) :
    push R (g ≫ f) a c hgf
      (u ≫ directImageComplexMap R f v ≫
        (CodexAIGC.DirectImageComposition.complexIso R g f M).hom) =
      push R f a b hf u ≫ push R g b c hg v := by
  cases hf
  cases hg
  apply HomologicalComplex.hom_ext
  intro n
  change (TopCat.Sheaf.pushforward (ModuleCat R) a).map
      (u.f n ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map (v.f n) ≫ 𝟙 _) ≫
      𝟙 _ ≫ 𝟙 _ =
    ((TopCat.Sheaf.pushforward (ModuleCat R) a).map (u.f n) ≫ 𝟙 _ ≫ 𝟙 _) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) a).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (v.f n)) ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Functor.map_comp, Functor.map_id, Category.comp_id]

end AugmentedLogPullback

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The actual geometric identity face is the Chapter-IV identity pair
map; all remaining fields of CompactLogPairMap are propositions. -/
theorem logFace_identity (q : SemiSimplexCategory) :
    G.logFace (𝟙 q) = CompactLogPairMap.identity (L.level q).compactification := by
  apply CompactLogPairMap.ext_map
  exact G.logFace_map_id q

/-- Equality of the actual geometric composite with the Chapter-IV
composite pair map, in the contravariant spatial direction. -/
theorem logFace_compose {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    G.logFace (f ≫ g) =
      CompactLogPairMap.compose (G.logFace f) (G.logFace g) := by
  apply CompactLogPairMap.ext_map
  exact G.logFace_map_comp f g

/-- The original source-level logarithmic identity, before augmentation
pushforward. The normalization is exactly the original chain map. -/
theorem pushedLogPullback_identity (q : SemiSimplexCategory) :
    AugmentedLogPullback.push ℂ (G.logFace (𝟙 q)).map
      (L.level q).augmentation (L.level q).augmentation
      (G.logFace_augmentation (𝟙 q)) (logPullbackMap (G.logFace (𝟙 q))) = 𝟙 _ := by
  have aux (P : CompactLogPairMap (L.level q).compactification
      (L.level q).compactification)
      (hP : P = CompactLogPairMap.identity (L.level q).compactification)
      (ha : P.map ≫ (L.level q).augmentation = (L.level q).augmentation) :
      AugmentedLogPullback.push ℂ P.map
        (L.level q).augmentation (L.level q).augmentation ha (logPullbackMap P) =
        𝟙 _ := by
    subst P
    rw [LogPullbackCoherence.chain_identity]
    exact AugmentedLogPullback.push_identity ℂ (L.level q).augmentation
      (logarithmicDeRham (L.level q).compactification.divisor.analytic) ha
  exact aux (G.logFace (𝟙 q)) (G.logFace_identity q) (G.logFace_augmentation (𝟙 q))

/-- Strict composition of the prescribed logarithmic pullbacks after
the actual augmentation direct-image identifications. -/
theorem pushedLogPullback_compose {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    AugmentedLogPullback.push ℂ (G.logFace (f ≫ g)).map
      (L.level q).augmentation (L.level s).augmentation
      (G.logFace_augmentation (f ≫ g)) (logPullbackMap (G.logFace (f ≫ g))) =
    AugmentedLogPullback.push ℂ (G.logFace f).map
      (L.level q).augmentation (L.level r).augmentation
      (G.logFace_augmentation f) (logPullbackMap (G.logFace f)) ≫
    AugmentedLogPullback.push ℂ (G.logFace g).map
      (L.level r).augmentation (L.level s).augmentation
      (G.logFace_augmentation g) (logPullbackMap (G.logFace g)) := by
  have aux (P : CompactLogPairMap (L.level q).compactification
      (L.level s).compactification)
      (hP : P = CompactLogPairMap.compose (G.logFace f) (G.logFace g))
      (ha : P.map ≫ (L.level q).augmentation = (L.level s).augmentation) :
      AugmentedLogPullback.push ℂ P.map
        (L.level q).augmentation (L.level s).augmentation ha (logPullbackMap P) =
      AugmentedLogPullback.push ℂ (G.logFace f).map
        (L.level q).augmentation (L.level r).augmentation
        (G.logFace_augmentation f) (logPullbackMap (G.logFace f)) ≫
      AugmentedLogPullback.push ℂ (G.logFace g).map
        (L.level r).augmentation (L.level s).augmentation
        (G.logFace_augmentation g) (logPullbackMap (G.logFace g)) := by
    subst P
    rw [LogPullbackCoherence.chain_compose]
    exact AugmentedLogPullback.push_compose ℂ (G.logFace f).map (G.logFace g).map
      (L.level q).augmentation (L.level r).augmentation (L.level s).augmentation
      (G.logFace_augmentation f) (G.logFace_augmentation g) ha
      (logPullbackMap (G.logFace f)) (logPullbackMap (G.logFace g))
  exact aux (G.logFace (f ≫ g)) (G.logFace_compose f g)
    (G.logFace_augmentation (f ≫ g))

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
