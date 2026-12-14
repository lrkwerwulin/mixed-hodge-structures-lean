import CodexAIGCNativeGodementStalkTotalSigns
import Mathlib.Algebra.Homology.TotalComplex

/-! Actual: the actual total augmentation and retraction,
including their genuine retraction identity. No total-QI premise is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def stalkIntegerSingleBicomplex (x : X) (K : CochainComplex (SheafCategory R X) ℤ) :
    HomologicalComplex₂ (ModuleCat.{u} R) (.up ℤ) (.up ℤ) :=
  ((integerStalkSingleFunctor R X x).mapHomologicalComplex (.up ℤ)).obj K

instance stalkIntegerSingleBicomplex_hasTotal (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    (stalkIntegerSingleBicomplex R X x K).HasTotal (.up ℤ) := by
  intro n
  infer_instance

def stalkBicomplexAugmentation (x : X) (K : CochainComplex (SheafCategory R X) ℤ) :
    stalkIntegerSingleBicomplex R X x K ⟶ stalkIntegerBicomplex R X x K :=
  (NatTrans.mapHomologicalComplex (integerStalkResolutionAugmentationNat R X x)
    (.up ℤ)).app K

def stalkBicomplexRetraction (x : X) (K : CochainComplex (SheafCategory R X) ℤ) :
    stalkIntegerBicomplex R X x K ⟶ stalkIntegerSingleBicomplex R X x K :=
  (NatTrans.mapHomologicalComplex (integerStalkResolutionRetractionNat R X x)
    (.up ℤ)).app K

def stalkTotalAugmentation (x : X) (K : CochainComplex (SheafCategory R X) ℤ) :
    (stalkIntegerSingleBicomplex R X x K).total (.up ℤ) ⟶
      (stalkIntegerBicomplex R X x K).total (.up ℤ) :=
  HomologicalComplex₂.total.map (stalkBicomplexAugmentation R X x K) (.up ℤ)

def stalkTotalRetraction (x : X) (K : CochainComplex (SheafCategory R X) ℤ) :
    (stalkIntegerBicomplex R X x K).total (.up ℤ) ⟶
      (stalkIntegerSingleBicomplex R X x K).total (.up ℤ) :=
  HomologicalComplex₂.total.map (stalkBicomplexRetraction R X x K) (.up ℤ)

lemma stalkTotalAugmentation_retraction (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    stalkTotalAugmentation R X x K ≫ stalkTotalRetraction R X x K = 𝟙 _ := by
  have h : stalkBicomplexAugmentation R X x K ≫
      stalkBicomplexRetraction R X x K = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact integerStalkResolutionAugmentation_retraction R X x (K.X i)
  change HomologicalComplex₂.total.map _ (.up ℤ) ≫
    HomologicalComplex₂.total.map _ (.up ℤ) = 𝟙 _
  rw [← HomologicalComplex₂.total.map_comp, h, HomologicalComplex₂.total.map_id]

end CodexAIGC.MixedHodge.NativeGodement


