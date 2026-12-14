import CodexAIGCNativeGodementBicomplex
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Whiskering

/-! Prepared and unverified: the actual Godement bicomplex is extended by
zero in negative vertical degrees and totalized using the native signed
total complex. The natural total augmentation is constructed between the
two actual total complexes. Its quasi-isomorphism is not asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def integerResolutionFunctor : SheafCategory R X ⥤ CochainComplex (SheafCategory R X) ℤ :=
  resolutionFunctor R X ⋙ ComplexShape.embeddingUpNat.extendFunctor (SheafCategory R X)

def integerSingleFunctor : SheafCategory R X ⥤ CochainComplex (SheafCategory R X) ℤ :=
  CochainComplex.single₀ (SheafCategory R X) ⋙
    ComplexShape.embeddingUpNat.extendFunctor (SheafCategory R X)

instance integerResolutionFunctor_additive : (integerResolutionFunctor R X).Additive := by
  unfold integerResolutionFunctor
  infer_instance

instance integerSingleFunctor_additive : (integerSingleFunctor R X).Additive := by
  unfold integerSingleFunctor
  infer_instance

def integerResolutionAugmentation : integerSingleFunctor R X ⟶ integerResolutionFunctor R X :=
  Functor.whiskerRight (resolutionAugmentationNat R X)
    (ComplexShape.embeddingUpNat.extendFunctor (SheafCategory R X))

def integerBicomplexFunctor : CochainComplex (SheafCategory R X) ℤ ⥤
    HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ) :=
  (integerResolutionFunctor R X).mapHomologicalComplex (.up ℤ)

def integerSingleColumnFunctor : CochainComplex (SheafCategory R X) ℤ ⥤
    HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ) :=
  (integerSingleFunctor R X).mapHomologicalComplex (.up ℤ)

def integerBicomplexAugmentation :
    integerSingleColumnFunctor R X ⟶ integerBicomplexFunctor R X :=
  NatTrans.mapHomologicalComplex (integerResolutionAugmentation R X) (.up ℤ)

instance integerBicomplexAugmentation_column_quasiIso
    (K : CochainComplex (SheafCategory R X) ℤ) (i : ℤ) :
    QuasiIso (((integerBicomplexAugmentation R X).app K).f i) := by
  change QuasiIso (extendMap (resolutionAugmentation R X (K.X i))
    ComplexShape.embeddingUpNat)
  letI : QuasiIso (resolutionAugmentation R X (K.X i)) :=
    resolutionAugmentation_quasiIso R X (K.X i)
  infer_instance

instance integerBicomplex_column_isStrictlyGE
    (K : CochainComplex (SheafCategory R X) ℤ) (i : ℤ) :
    CochainComplex.IsStrictlyGE (((integerBicomplexFunctor R X).obj K).X i) 0 := by
  change CochainComplex.IsStrictlyGE
    (((resolutionFunctor R X).obj (K.X i)).extend ComplexShape.embeddingUpNat) 0
  infer_instance

theorem integerBicomplex_term_isZero_of_horizontal
    (K : CochainComplex (SheafCategory R X) ℤ) (i j : ℤ)
    (h : IsZero (K.X i)) :
    IsZero ((((integerBicomplexFunctor R X).obj K).X i).X j) :=
  (HomologicalComplex.eval (SheafCategory R X) (.up ℤ) j).map_isZero
    ((integerResolutionFunctor R X).map_isZero h)

instance integerBicomplex_hasTotal
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ)) : B.HasTotal (.up ℤ) := by
  intro n
  infer_instance

def totalResolutionFunctor : CochainComplex (SheafCategory R X) ℤ ⥤
    CochainComplex (SheafCategory R X) ℤ :=
  integerBicomplexFunctor R X ⋙
    HomologicalComplex₂.totalFunctor (SheafCategory R X) (.up ℤ) (.up ℤ) (.up ℤ)

def totalSingleColumnFunctor : CochainComplex (SheafCategory R X) ℤ ⥤
    CochainComplex (SheafCategory R X) ℤ :=
  integerSingleColumnFunctor R X ⋙
    HomologicalComplex₂.totalFunctor (SheafCategory R X) (.up ℤ) (.up ℤ) (.up ℤ)

def totalBicomplexAugmentation : totalSingleColumnFunctor R X ⟶ totalResolutionFunctor R X :=
  Functor.whiskerRight (integerBicomplexAugmentation R X)
    (HomologicalComplex₂.totalFunctor (SheafCategory R X) (.up ℤ) (.up ℤ) (.up ℤ))

end CodexAIGC.MixedHodge.NativeGodement
