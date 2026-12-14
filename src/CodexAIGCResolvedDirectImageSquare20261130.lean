import CodexAIGCResolvedLogFaceCoherence20261130

/-!
# Resolving an already proved cross-space square

The only input square here is an equality of the actual original complex
maps. Functoriality of total Godement resolution and naturality of its
specified direct-image comparison produce the resolved square. This
generic lemma will be applied to the proved logarithmic inclusion square;
no geometric naturality field is added to any input record.

The square uses the actual proved `totalMap_naturality`. Its generic
proofs passed the exact174-line check with standard logical axioms. This
file does not construct every vertex of the original beta zigzag.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge NativeModuleSheaves
open PetersSteenbrink.Ch04
namespace ResolvedDirectImage

/-- The identity-component presentation comparison is natural on
actual complex maps. The proof only checks these components. -/
theorem directImageMap_to_mapped (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) {K L : CochainComplex (ModuleSheaf R S) ℤ} (e : K ⟶ L) :
    directImageComplexMap R f e ≫ (mappedDirectImageIso R f L).inv =
      (mappedDirectImageIso R f K).inv ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map e := by
  apply HomologicalComplex.hom_ext
  intro n
  change (TopCat.Sheaf.pushforward (ModuleCat R) f).map (e.f n) ≫ 𝟙 _ =
    𝟙 _ ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map (e.f n)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Total Godement resolution sends an actual cross-space square to a
square in the literal mapped-complex presentation. -/
theorem mappedPullback_square (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T)
    {K K' : CochainComplex (ModuleSheaf R T) ℤ}
    {L L' : CochainComplex (ModuleSheaf R S) ℤ}
    (u : K ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj L)
    (v : K' ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj L')
    (eK : K ⟶ K') (eL : L ⟶ L')
    (hs : eK ≫ v = u ≫
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map eL) :
    (NativeGodement.totalResolutionFunctor R T).map eK ≫ mappedPullback R f v =
      mappedPullback R f u ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
          ((NativeGodement.totalResolutionFunctor R S).map eL) := by
  let G := NativeGodement.totalResolutionFunctor R T
  let H := NativeGodement.totalResolutionFunctor R S
  let F := (TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)
  calc
    G.map eK ≫ mappedPullback R f v =
        G.map (eK ≫ v) ≫ NativeGodement.DirectImageComparison.totalMap R f L' := by
      change G.map eK ≫ (G.map v ≫ NativeGodement.DirectImageComparison.totalMap R f L') =
        G.map (eK ≫ v) ≫ NativeGodement.DirectImageComparison.totalMap R f L'
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun w => w ≫ NativeGodement.DirectImageComparison.totalMap R f L')
          (G.map_comp eK v).symm)
    _ = G.map (u ≫ F.map eL) ≫
        NativeGodement.DirectImageComparison.totalMap R f L' :=
      congrArg (fun w => G.map w ≫ NativeGodement.DirectImageComparison.totalMap R f L') hs
    _ = G.map u ≫ (G.map (F.map eL) ≫
        NativeGodement.DirectImageComparison.totalMap R f L') := by
      exact (congrArg (fun w => w ≫ NativeGodement.DirectImageComparison.totalMap R f L')
        (G.map_comp u (F.map eL))).trans (Category.assoc _ _ _)
    _ = G.map u ≫ (NativeGodement.DirectImageComparison.totalMap R f L ≫
        F.map (H.map eL)) :=
      congrArg (fun w => G.map u ≫ w)
        (NativeGodement.DirectImageComparison.totalMap_naturality R f eL)
    _ = mappedPullback R f u ≫ F.map (H.map eL) := by
      exact (Category.assoc _ _ _).symm

/-- The actual resolved pullback preserves a proved cross-space square,
with all presentation isomorphisms retained and accounted for. -/
theorem pullback_square (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T)
    {K K' : CochainComplex (ModuleSheaf R T) ℤ}
    {L L' : CochainComplex (ModuleSheaf R S) ℤ}
    (u : K ⟶ directImageComplex R f L)
    (v : K' ⟶ directImageComplex R f L')
    (eK : K ⟶ K') (eL : L ⟶ L')
    (hs : eK ≫ v = u ≫ directImageComplexMap R f eL) :
    (NativeGodement.totalResolutionFunctor R T).map eK ≫ pullback R f v =
      pullback R f u ≫ directImageComplexMap R f
        ((NativeGodement.totalResolutionFunctor R S).map eL) := by
  let G := NativeGodement.totalResolutionFunctor R T
  let H := NativeGodement.totalResolutionFunctor R S
  let F := (TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)
  have hm : eK ≫ (v ≫ (mappedDirectImageIso R f L').inv) =
      (u ≫ (mappedDirectImageIso R f L).inv) ≫ F.map eL := by
    calc
      _ = (eK ≫ v) ≫ (mappedDirectImageIso R f L').inv := (Category.assoc _ _ _).symm
      _ = (u ≫ directImageComplexMap R f eL) ≫ (mappedDirectImageIso R f L').inv :=
        congrArg (fun w => w ≫ (mappedDirectImageIso R f L').inv) hs
      _ = u ≫ ((mappedDirectImageIso R f L).inv ≫ F.map eL) :=
        (Category.assoc _ _ _).trans
          (congrArg (fun w => u ≫ w) (directImageMap_to_mapped R f eL))
      _ = _ := (Category.assoc _ _ _).symm
  apply (cancel_mono (mappedDirectImageIso R f (H.obj L')).inv).1
  calc
    (G.map eK ≫ pullback R f v) ≫ (mappedDirectImageIso R f (H.obj L')).inv =
        G.map eK ≫ mappedPullback R f (v ≫ (mappedDirectImageIso R f L').inv) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun w => G.map eK ≫ w) (pullback_to_mapped R f v))
    _ = mappedPullback R f (u ≫ (mappedDirectImageIso R f L).inv) ≫ F.map (H.map eL) :=
      mappedPullback_square R f _ _ eK eL hm
    _ = (pullback R f u ≫ (mappedDirectImageIso R f (H.obj L)).inv) ≫ F.map (H.map eL) :=
      congrArg (fun w => w ≫ F.map (H.map eL)) (pullback_to_mapped R f u).symm
    _ = (pullback R f u ≫ directImageComplexMap R f (H.map eL)) ≫
        (mappedDirectImageIso R f (H.obj L')).inv :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun w => pullback R f u ≫ w)
          (directImageMap_to_mapped R f (H.map eL)).symm).trans
          (Category.assoc _ _ _).symm)

end ResolvedDirectImage
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
