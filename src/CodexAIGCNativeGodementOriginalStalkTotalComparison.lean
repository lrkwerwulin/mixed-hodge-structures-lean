import CodexAIGCNativeGodementStalkAugmentationComparison
import CodexAIGCNativeGodementStalkTotalComplexComparison
import CodexAIGCNativeGodementStalkTotalQuasiIso

/-! Actual: the original sheaf totalization and the constructed
stalk contraction are related by actual chain isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def originalStalkResolutionBicomplexIso (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    stalkMappedBicomplex R X x ((integerBicomplexFunctor R X).obj K) ≅
      stalkIntegerBicomplex R X x K :=
  (NatIso.mapHomologicalComplex (extendedResolutionStalkIso R X x) (.up ℤ)).app K

def originalStalkSingleBicomplexIso (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    stalkMappedBicomplex R X x ((integerSingleColumnFunctor R X).obj K) ≅
      stalkIntegerSingleBicomplex R X x K :=
  (NatIso.mapHomologicalComplex (extendedSingleStalkNatIso R X x) (.up ℤ)).app K

lemma originalStalkBicomplexAugmentation_square (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    (((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).mapHomologicalComplex
        (.up ℤ)).map ((integerBicomplexAugmentation R X).app K) ≫
      (originalStalkResolutionBicomplexIso R X x K).hom =
    (originalStalkSingleBicomplexIso R X x K).hom ≫
      stalkBicomplexAugmentation R X x K := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact integerAugmentation_stalk_square R X x (K.X i)

def originalStalkResolutionTotalIso (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).obj
        ((totalResolutionFunctor R X).obj K) ≅
      (stalkIntegerBicomplex R X x K).total (.up ℤ) :=
  stalkTotalComplexIso R X x ((integerBicomplexFunctor R X).obj K) ≪≫
    HomologicalComplex₂.total.mapIso (originalStalkResolutionBicomplexIso R X x K) (.up ℤ)

def originalStalkSingleTotalIso (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).obj
        ((totalSingleColumnFunctor R X).obj K) ≅
      (stalkIntegerSingleBicomplex R X x K).total (.up ℤ) :=
  stalkTotalComplexIso R X x ((integerSingleColumnFunctor R X).obj K) ≪≫
    HomologicalComplex₂.total.mapIso (originalStalkSingleBicomplexIso R X x K) (.up ℤ)

end CodexAIGC.MixedHodge.NativeGodement



