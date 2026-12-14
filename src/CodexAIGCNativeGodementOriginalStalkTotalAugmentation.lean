import CodexAIGCNativeGodementOriginalStalkTotalComparison

/-! Actual: actual naturality of stalk-total comparison and
compatibility with the original total augmentation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma stalkTotalComplexIso_naturality (x : X)
    {B C : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ)}
    [B.HasTotal (.up ℤ)] [C.HasTotal (.up ℤ)] (f : B ⟶ C) :
    ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).map
        (HomologicalComplex₂.total.map f (.up ℤ)) ≫
      (stalkTotalComplexIso R X x C).hom =
    (stalkTotalComplexIso R X x B).hom ≫
      HomologicalComplex₂.total.map
        ((((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).mapHomologicalComplex
          (.up ℤ)).map f) (.up ℤ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply stalkTotal_hom_ext R X x B n
  intro i j hn
  simp only [comp_f, Functor.mapHomologicalComplex_map_f,
    stalkTotalComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  rw [← Category.assoc, ← Functor.map_comp,
    HomologicalComplex₂.ιTotal_map, Functor.map_comp, Category.assoc,
    stalkTotalDegreeIso_inclusion]
  rw [← Category.assoc, stalkTotalDegreeIso_inclusion,
    HomologicalComplex₂.ιTotal_map]
  rfl

private lemma combineSquares {C : Type*} [Category C]
    {A B A' B' A'' B'' : C}
    {f : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {g : A' ⟶ B'}
    {c : A' ⟶ A''} {d : B' ⟶ B''} {h : A'' ⟶ B''}
    (h₁ : f ≫ b = a ≫ g) (h₂ : g ≫ d = c ≫ h) :
    f ≫ (b ≫ d) = (a ≫ c) ≫ h := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

lemma originalStalkTotalAugmentation_square (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).map
        ((totalBicomplexAugmentation R X).app K) ≫
      (originalStalkResolutionTotalIso R X x K).hom =
    (originalStalkSingleTotalIso R X x K).hom ≫
      stalkTotalAugmentation R X x K := by
  have h₁ := stalkTotalComplexIso_naturality R X x
    ((integerBicomplexAugmentation R X).app K)
  have h₂ := congrArg (fun f => HomologicalComplex₂.total.map f (.up ℤ))
    (originalStalkBicomplexAugmentation_square R X x K)
  simp only [HomologicalComplex₂.total.map_comp] at h₂
  exact combineSquares h₁ h₂

instance originalTotalAugmentation_stalk_quasiIso (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    QuasiIso (((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).map
      ((totalBicomplexAugmentation R X).app K)) := by
  let f := ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).map
    ((totalBicomplexAugmentation R X).app K)
  have hf : QuasiIso (f ≫ (originalStalkResolutionTotalIso R X x K).hom) := by
    rw [originalStalkTotalAugmentation_square]
    infer_instance
  exact (quasiIso_iff_comp_right f (originalStalkResolutionTotalIso R X x K).hom).mp hf

end CodexAIGC.MixedHodge.NativeGodement



