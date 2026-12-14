import CodexAIGCNativeGodementStalkComplexFunctor

/-! Actual: horizontal naturality of the actual vertical
contraction, including its integer zero extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma stalkResolutionHomotopyComponent_naturality (x : X)
    {A B : SheafCategory R X} (f : A ⟶ B) (i j : ℕ) :
    (stalkResolutionMap R X x f).f i ≫
        (stalkResolutionContraction R X x B).hom i j =
      (stalkResolutionContraction R X x A).hom i j ≫
        (stalkResolutionMap R X x f).f j := by
  change _ ≫ stalkResolutionHomotopyComponent R X x B i j =
    stalkResolutionHomotopyComponent R X x A i j ≫ _
  by_cases h : i=j+1
  · subst i
    simp only [stalkResolutionHomotopyComponent_succ]
    exact stalkContractionStep_naturality R X x f j
  · simp [stalkResolutionHomotopyComponent, h]

lemma integerStalkResolutionHomotopyComponent_naturality (x : X)
    {A B : SheafCategory R X} (f : A ⟶ B) (i j : ℤ) :
    (integerStalkResolutionMap R X x f).f i ≫
        (integerStalkResolutionContraction R X x B).hom i j =
      (integerStalkResolutionContraction R X x A).hom i j ≫
        (integerStalkResolutionMap R X x f).f j := by
  change (extendMap (stalkResolutionMap R X x f)
      ComplexShape.embeddingUpNat).f i ≫
        Homotopy.extend.hom ComplexShape.embeddingUpNat
          (stalkResolutionContraction R X x B).hom i j =
    Homotopy.extend.hom ComplexShape.embeddingUpNat
        (stalkResolutionContraction R X x A).hom i j ≫
      (extendMap (stalkResolutionMap R X x f)
        ComplexShape.embeddingUpNat).f j
  by_cases hi : ∃ a, ComplexShape.embeddingUpNat.f a = i
  · obtain ⟨a, ha⟩ := hi
    by_cases hj : ∃ b, ComplexShape.embeddingUpNat.f b = j
    · obtain ⟨b, hb⟩ := hj
      rw [extendMap_f _ _ ha, extendMap_f _ _ hb,
        Homotopy.extend.hom_eq _ _ ha hb, Homotopy.extend.hom_eq _ _ ha hb]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc ((stalkResolutionMap R X x f).f a),
        stalkResolutionHomotopyComponent_naturality]
      simp only [Category.assoc]
    · have hj' : ∀ b, ComplexShape.embeddingUpNat.f b ≠ j :=
        fun b hb => hj ⟨b,hb⟩
      rw [Homotopy.extend.hom_eq_zero₂ _ _ _ _ hj',
        Homotopy.extend.hom_eq_zero₂ _ _ _ _ hj', comp_zero, zero_comp]
  · have hi' : ∀ a, ComplexShape.embeddingUpNat.f a ≠ i :=
      fun a ha => hi ⟨a,ha⟩
    rw [Homotopy.extend.hom_eq_zero₁ _ _ _ _ hi',
      Homotopy.extend.hom_eq_zero₁ _ _ _ _ hi', comp_zero, zero_comp]

end CodexAIGC.MixedHodge.NativeGodement


