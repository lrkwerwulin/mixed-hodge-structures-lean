import CodexAIGCPuncturedSmoothDirectImageSections
import CodexAIGCComplexSmoothGodementComparison
import CodexAIGCDirectImageCochainFunctor
import CodexAIGCExtendToFunctorMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open scoped Manifold ContDiff

namespace CodexAIGC.PuncturedSmoothDirectImageComplex

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open AnalyticRealAtlas PuncturedSmoothDirectImageSections

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
local instance atlasCharted : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance realManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

private abbrev G :=
  TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion

local instance : (G D).Additive where
  map_add := by intros; rfl

private abbrev modelNat :=
  ComplexSmoothAugmentation.sheafComplex (M := D.openComplement) (𝓘(ℝ,Coordinates X))

def smoothPlus : CochainComplex.Plus (ModuleSheaf ℂ (TopCat.of D.openComplement)) :=
  ComplexSmoothGodementComparison.plus (M := D.openComplement) (𝓘(ℝ,Coordinates X))

def rawIso (p : ℕ) : (modelNat D).X p ≅ rawSmooth D p :=
  asIso ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of D.openComplement))
    (ModuleCat ℂ)).counit.app (rawSmooth D p))

private theorem rawComm (p : ℕ) :
    (modelNat D).d p (p+1) ≫ (rawIso D (p+1)).hom =
      (rawIso D p).hom ≫ rawDifferential D p := by
  rw [ComplexSmoothAugmentation.sheafComplex_d]
  exact (sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of D.openComplement))
    (ModuleCat ℂ)).counit.naturality (rawDifferential D p)

theorem rawInvComm (p : ℕ) :
    rawDifferential D p ≫ (rawIso D (p+1)).inv =
      (rawIso D p).inv ≫ (modelNat D).d p (p+1) := by
  apply (cancel_mono (rawIso D (p+1)).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,rawComm D p]
  rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]

def naturalMap : puncturedDeRhamNat D ⟶ ((G D).mapHomologicalComplex (.up ℕ)).obj (modelNat D) :=
  CochainComplex.ofHom (fun p => sheafMap D p ≫ (G D).map (rawIso D p).inv) (by
    intro p
    change (sheafMap D p ≫ (G D).map (rawIso D p).inv) ≫
        (G D).map ((modelNat D).d p (p+1)) =
      (puncturedDeRhamNat D).d p (p+1) ≫ (sheafMap D (p+1) ≫ (G D).map (rawIso D (p+1)).inv)
    rw [Category.assoc,← Functor.map_comp,← rawInvComm D p,Functor.map_comp,← Category.assoc]
    rw [← sheafComm D p]
    simp only [puncturedDeRhamNat,CochainComplex.of_d,Category.assoc])

/-- The actual map from the original punctured holomorphic complex into
the ordinary direct image of the native smooth complex. -/
def map : (puncturedPlus D).obj ⟶ directImageComplex ℂ D.inclusion (smoothPlus D).obj :=
  ExtendToFunctorMap.map (G D) (modelNat D) ComplexShape.embeddingUpNat (naturalMap D) ≫
    (DirectImageCochainFunctor.nativeIso ℂ D.inclusion (smoothPlus D).obj).inv

#print axioms naturalMap
#print axioms map

end CodexAIGC.PuncturedSmoothDirectImageComplex
