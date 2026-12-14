import CodexAIGCNativeGodementStalkHomotopy
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! Actual: extension of the genuine stalk contraction by
zero to integer degrees, using the native extension of chain homotopies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def integerStalkResolutionComplex (x : X) (A : SheafCategory R X) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (stalkResolutionComplex R X x A).extend ComplexShape.embeddingUpNat

def integerStalkSingleComplex (x : X) (A : SheafCategory R X) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ((CochainComplex.single₀ (ModuleCat.{u} R)).obj
    ((godementStalkFunctor R X x).obj A)).extend ComplexShape.embeddingUpNat

def integerStalkResolutionAugmentation (x : X) (A : SheafCategory R X) :
    integerStalkSingleComplex R X x A ⟶ integerStalkResolutionComplex R X x A :=
  extendMap (stalkResolutionAugmentation R X x A) ComplexShape.embeddingUpNat

def integerStalkResolutionRetraction (x : X) (A : SheafCategory R X) :
    integerStalkResolutionComplex R X x A ⟶ integerStalkSingleComplex R X x A :=
  extendMap (stalkResolutionRetraction R X x A) ComplexShape.embeddingUpNat

lemma integerStalkResolutionAugmentation_retraction (x : X) (A : SheafCategory R X) :
    integerStalkResolutionAugmentation R X x A ≫
      integerStalkResolutionRetraction R X x A = 𝟙 _ := by
  change extendMap _ _ ≫ extendMap _ _ = _
  rw [← extendMap_comp, stalkResolutionAugmentation_retraction, extendMap_id]
  rfl

def integerStalkResolutionContraction (x : X) (A : SheafCategory R X) :
    Homotopy (𝟙 (integerStalkResolutionComplex R X x A))
      (integerStalkResolutionRetraction R X x A ≫
        integerStalkResolutionAugmentation R X x A) where
  hom := Homotopy.extend.hom ComplexShape.embeddingUpNat
    (stalkResolutionContraction R X x A).hom
  zero i j h := (stalkResolutionContraction R X x A).extend
    ComplexShape.embeddingUpNat |>.zero i j h
  comm i := by
    simpa only [integerStalkResolutionComplex, integerStalkResolutionRetraction,
      integerStalkResolutionAugmentation, Homotopy.extend, extendMap_id, extendMap_comp] using
      ((stalkResolutionContraction R X x A).extend ComplexShape.embeddingUpNat).comm i

instance integerStalkResolutionComplex_isStrictlyGE (x : X) (A : SheafCategory R X) :
    (integerStalkResolutionComplex R X x A).IsStrictlyGE 0 := by
  unfold integerStalkResolutionComplex
  infer_instance

end CodexAIGC.MixedHodge.NativeGodement




