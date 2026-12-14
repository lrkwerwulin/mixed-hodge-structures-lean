import CodexAIGCNativeBicomplexTotalExactFunctor
import CodexAIGCComplexEmbeddingExactFunctor

/-! Prepared and unverified: the actual integer Godement resolution,
its actual bicomplex functor, and its actual signed total resolution
functor are exact. No filtered-grade comparison or total-QI is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance integerResolutionFunctor_preservesHomology :
    (integerResolutionFunctor R X).PreservesHomology := by
  apply ((integerResolutionFunctor R X).exact_tfae.out 1 2).mp
  intro S hS
  let G : CochainComplex (SheafCategory R X) ℕ ⥤
      CochainComplex (SheafCategory R X) ℤ :=
    ComplexShape.embeddingUpNat.extendFunctor (SheafCategory R X)
  change ((S.map (resolutionFunctor R X)).map G).Exact
  have hmap₁ : ∀ T : ShortComplex (SheafCategory R X),
      T.Exact → (T.map (resolutionFunctor R X)).Exact :=
    ((resolutionFunctor R X).exact_tfae.out 2 1).mp
      (inferInstance : (resolutionFunctor R X).PreservesHomology)
  have hmap₂ : ∀ T : ShortComplex (CochainComplex (SheafCategory R X) ℕ),
      T.Exact → (T.map G).Exact :=
    (G.exact_tfae.out 2 1).mp (inferInstance : G.PreservesHomology)
  exact hmap₂ _ (hmap₁ S hS)

instance integerBicomplexFunctor_additive : (integerBicomplexFunctor R X).Additive := by
  unfold integerBicomplexFunctor
  infer_instance

instance integerBicomplexFunctor_preservesHomology :
    (integerBicomplexFunctor R X).PreservesHomology := by
  apply ((integerBicomplexFunctor R X).exact_tfae.out 1 2).mp
  intro S hS
  apply HomologicalComplex.exact_of_degreewise_exact
  intro i
  change ((S.map (HomologicalComplex.eval (SheafCategory R X) (.up ℤ) i)).map
    (integerResolutionFunctor R X)).Exact
  exact (hS.map (HomologicalComplex.eval (SheafCategory R X) (.up ℤ) i)).map
    (integerResolutionFunctor R X)

instance totalResolutionFunctor_additive : (totalResolutionFunctor R X).Additive := by
  unfold totalResolutionFunctor
  infer_instance

instance totalResolutionFunctor_preservesHomology :
    (totalResolutionFunctor R X).PreservesHomology := by
  apply ((totalResolutionFunctor R X).exact_tfae.out 1 2).mp
  intro S hS
  let G := HomologicalComplex₂.totalFunctor (SheafCategory R X)
    (.up ℤ) (.up ℤ) (.up ℤ)
  change ((S.map (integerBicomplexFunctor R X)).map G).Exact
  have hmap₁ : ∀ T : ShortComplex (CochainComplex (SheafCategory R X) ℤ),
      T.Exact → (T.map (integerBicomplexFunctor R X)).Exact :=
    ((integerBicomplexFunctor R X).exact_tfae.out 2 1).mp
      (inferInstance : (integerBicomplexFunctor R X).PreservesHomology)
  have hmap₂ : ∀ T : ShortComplex
      (HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ)),
      T.Exact → (T.map G).Exact :=
    (G.exact_tfae.out 2 1).mp (inferInstance : G.PreservesHomology)
  exact hmap₂ _ (hmap₁ S hS)

end CodexAIGC.MixedHodge.NativeGodement
