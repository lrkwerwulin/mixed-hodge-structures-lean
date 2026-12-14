import CodexAIGCSmallContinuousSingularCoverRefinement
import CodexAIGCContinuousCochainOpenLiftMaps

/-! The genuine whole topological space and its top open subset induce
actual native continuous singular chain and cochain isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M : Type} [TopologicalSpace M]

def continuousTopOpenIso : TopCat.of M ≅ TopCat.of (⊤ : Opens M) where
  hom := TopCat.ofHom ⟨fun x => ⟨x,trivial⟩,continuous_id.subtype_mk _⟩
  inv := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

def continuousSingularTopOpenChainIso :
    continuousSingularChainComplex (M := M) ≅
      continuousSingularChainComplex (M := (⊤ : Opens M)) :=
  (continuousChainFunctor ℝ).mapIso (continuousTopOpenIso (M := M))

def continuousSingularTopOpenCochainIso :
    continuousSingularCochainComplex (M := M) ≅
      continuousSingularCochainComplex (M := (⊤ : Opens M)) where
  hom := dualChainMap (continuousSingularTopOpenChainIso (M := M)).inv
  inv := dualChainMap (continuousSingularTopOpenChainIso (M := M)).hom
  hom_inv_id := by
    rw [←dualChainMap_comp,Iso.hom_inv_id,dualChainMap_id]
  inv_hom_id := by
    rw [←dualChainMap_comp,Iso.inv_hom_id,dualChainMap_id]

lemma continuousSingularTopOpenCochainIso_restriction (U : Opens M) :
    (continuousSingularTopOpenCochainIso (M := M)).hom ≫
      openContinuousCochainPullback (Opens.inclusion (show U ≤ ⊤ from le_top))
        (continuous_inclusion le_top) =
      openContinuousCochainPullback (Subtype.val : U → M) continuous_subtype_val := by
  change openContinuousCochainPullback (Subtype.val : (⊤ : Opens M) → M)
    continuous_subtype_val ≫ _ = _
  rw [←openContinuousCochainPullback_comp]
  rfl

end CodexAIGC.MixedHodge.ContinuousSingular
