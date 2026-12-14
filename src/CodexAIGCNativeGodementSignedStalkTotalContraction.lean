import CodexAIGCNativeGodementStalkComplexFunctor
import Mathlib.Algebra.Homology.TotalComplex

/-! Actual: the actual signed candidate for contraction of
the stalk Godement total complex, constructed from the previously derived
vertical homotopy. The total Homotopy commutation proof is not asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def stalkIntegerBicomplex (x : X) (K : CochainComplex (SheafCategory R X) ℤ) :
    HomologicalComplex₂ (ModuleCat.{u} R) (.up ℤ) (.up ℤ) :=
  ((integerStalkResolutionFunctor R X x).mapHomologicalComplex (.up ℤ)).obj K

instance stalkIntegerBicomplex_hasTotal (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    (stalkIntegerBicomplex R X x K).HasTotal (.up ℤ) := by
  intro n
  infer_instance

def signedStalkTotalContractionComponent (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) (n m : ℤ) :
    ((stalkIntegerBicomplex R X x K).total (.up ℤ)).X n ⟶
      ((stalkIntegerBicomplex R X x K).total (.up ℤ)).X m :=
  (stalkIntegerBicomplex R X x K).totalDesc (fun i j _ =>
    (ComplexShape.up ℤ).ε i •
      ((integerStalkResolutionContraction R X x (K.X i)).hom j (j-1) ≫
        (stalkIntegerBicomplex R X x K).ιTotalOrZero (.up ℤ) i (j-1) m))

@[reassoc] lemma ι_signedStalkTotalContractionComponent (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) (i j n m : ℤ)
    (hn : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n) :
    (stalkIntegerBicomplex R X x K).ιTotal (.up ℤ) i j n hn ≫
      signedStalkTotalContractionComponent R X x K n m =
    (ComplexShape.up ℤ).ε i •
      ((integerStalkResolutionContraction R X x (K.X i)).hom j (j-1) ≫
        (stalkIntegerBicomplex R X x K).ιTotalOrZero (.up ℤ) i (j-1) m) := by
  exact HomologicalComplex₂.ι_totalDesc _ _ i j hn

lemma signedStalkTotalContractionComponent_zero (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) (n m : ℤ) (h : ¬m+1=n) :
    signedStalkTotalContractionComponent R X x K n m = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j hn
  rw [ι_signedStalkTotalContractionComponent, comp_zero]
  have hm : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j-1) ≠ m := by
    change i + (j-1) ≠ m
    change i+j=n at hn
    omega
  rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ hm, comp_zero, smul_zero]

end CodexAIGC.MixedHodge.NativeGodement

