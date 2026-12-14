import CodexAIGCModuleSubcomplexGradedNaturality
import CodexAIGCNativeGodementSectionsGradedComparison
import CodexAIGCNativeSheafWeightedMaps

/-! Actual: local GammaTotG quotient comparisons are
natural for genuine weighted source maps. Gamma is never declared globally
exact; the quotient comparison uses the existing bounded-kernel theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves
  ModuleSubcomplexFiltrations ExactFunctorFiltrations
variable {K : Type} [Field K] {X : TopCat}
/-- Pure categorical cancellation: the five actual projection squares imply
naturality, independently of the implementation of their objects. -/
private lemma godementProjectionSquares_naturality
    {E : Type*} [Category E]
    {A B C D A' B' C' D' : E}
    (p : A ⟶ B) (p' : A' ⟶ B') [Epi p]
    (e : B ⟶ C) (e' : B' ⟶ C')
    (i : A ⟶ D) (i' : A' ⟶ D') (q : D ⟶ C) (q' : D' ⟶ C')
    (l : A ⟶ A') (w : B ⟶ B') (u : D ⟶ D') (v : C ⟶ C')
    (hp : p ≫ e = i ≫ q) (hp' : p' ≫ e' = i' ≫ q')
    (hw : p ≫ w = l ≫ p') (hv : q ≫ v = u ≫ q')
    (hl : l ≫ i' = i ≫ u) : e ≫ v = w ≫ e' := by
  apply (cancel_epi p).mp
  have h₁ : p ≫ (e ≫ v) = i ≫ (q ≫ v) := by
    rw [← Category.assoc, hp, Category.assoc]
  have h₂ : i ≫ (q ≫ v) = l ≫ (i' ≫ q') := by
    rw [hv, ← Category.assoc, ← hl, Category.assoc]
  have h₃ : l ≫ (i' ≫ q') = p ≫ (w ≫ e') := by
    rw [← hp', ← Category.assoc, ← hw, Category.assoc]
  exact Eq.trans h₁ (Eq.trans h₂ h₃)

@[irreducible] def godementMappedWeightLayer {C D : BoundedFiltered K X}
    (g : WeightedMap C D) (a : ℤ) :
    (mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.weight.step a) :
      CochainComplex (ModuleCat K) ℤ) ⟶
    mappedSubobject (nativeGodementSectionsComplexFunctor K X) (D.weight.step a) :=
  (mappedSubobjectIso _ (C.weight.step a)).hom ≫
    (nativeGodementSectionsComplexFunctor K X).map (g.weightMap a) ≫
    (mappedSubobjectIso _ (D.weight.step a)).inv

lemma godementMappedWeightLayer_arrow {C D : BoundedFiltered K X}
    (g : WeightedMap C D) (a : ℤ) :
    godementMappedWeightLayer g a ≫
      (mappedSubobject (nativeGodementSectionsComplexFunctor K X) (D.weight.step a)).arrow =
    (mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.weight.step a)).arrow ≫
      (nativeGodementSectionsComplexFunctor K X).map g.chainMap := by
  unfold godementMappedWeightLayer
  rw [Category.assoc, Category.assoc, mappedSubobjectIso_inv_arrow,
    ← CategoryTheory.Functor.map_comp, g.comm, CategoryTheory.Functor.map_comp,
    ← Category.assoc, mappedSubobjectIso_hom_arrow]

@[irreducible] def godementMappedCategoricalGradedMap {C D : BoundedFiltered K X}
    (g : WeightedMap C D) (a : ℤ) :=
  rangeCategoricalGradedMap
    (fun b => mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.weight.step b))
    (fun b => mappedSubobject (nativeGodementSectionsComplexFunctor K X) (D.weight.step b))
    ((mappedSubobject_monotone _).comp C.weight.monotone)
    ((mappedSubobject_monotone _).comp D.weight.monotone)
    ((nativeGodementSectionsComplexFunctor K X).map g.chainMap)
    (godementMappedWeightLayer g) (godementMappedWeightLayer_arrow g) a

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 300000 in
lemma Increasing.nativeGodementSectionsGradedIso_naturality
    {C D : BoundedFiltered K X} (g : WeightedMap C D)
    (NC ND a : ℤ) [C.complex.IsStrictlyGE NC] [D.complex.IsStrictlyGE ND] :
    (C.weight.nativeGodementSectionsGradedIso a NC).hom ≫
      (nativeGodementSectionsComplexFunctor K X).map (g.gradedMap a) =
    godementMappedCategoricalGradedMap g a ≫
      (D.weight.nativeGodementSectionsGradedIso a ND).hom := by
  let F := nativeGodementSectionsComplexFunctor K X
  let pC := cokernel.π (Subobject.ofLE
    (mappedSubobject F (C.weight.step (a-1))) (mappedSubobject F (C.weight.step a))
    (mappedSubobject_monotone F (C.weight.monotone (by omega))))
  let pD := cokernel.π (Subobject.ofLE
    (mappedSubobject F (D.weight.step (a-1))) (mappedSubobject F (D.weight.step a))
    (mappedSubobject_monotone F (D.weight.monotone (by omega))))
  have hc := nativeGodementSectionsMappedSubquotientIso_projection K X
      (C.weight.step (a-1)) (C.weight.step a) (C.weight.monotone (by omega)) NC
  have hd := nativeGodementSectionsMappedSubquotientIso_projection K X
      (D.weight.step (a-1)) (D.weight.step a) (D.weight.monotone (by omega)) ND
  have hm : pC ≫ godementMappedCategoricalGradedMap g a =
      godementMappedWeightLayer g a ≫ pD := by
    unfold godementMappedCategoricalGradedMap
    dsimp only [F, pC, pD, rangeCategoricalGradedMap, cokernel.map]
    erw [cokernel.π_desc]
  have hn : F.map (cokernel.π (C.weight.gradedInclusion a)) ≫ F.map (g.gradedMap a) =
      F.map (g.weightMap a) ≫ F.map (cokernel.π (D.weight.gradedInclusion a)) := by
    have hp : cokernel.π (C.weight.gradedInclusion a) ≫ g.gradedMap a =
        g.weightMap a ≫ cokernel.π (D.weight.gradedInclusion a) := by
      dsimp only [WeightedMap.gradedMap, cokernel.map]
      erw [cokernel.π_desc]
    have h := congrArg (fun m => F.map m) hp
    exact ((F.map_comp _ _).symm.trans h).trans (F.map_comp _ _)
  have hl : godementMappedWeightLayer g a ≫ (mappedSubobjectIso F (D.weight.step a)).hom =
      (mappedSubobjectIso F (C.weight.step a)).hom ≫ F.map (g.weightMap a) := by
    unfold godementMappedWeightLayer
    dsimp only [F]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact godementProjectionSquares_naturality pC pD
    (C.weight.nativeGodementSectionsGradedIso a NC).hom
    (D.weight.nativeGodementSectionsGradedIso a ND).hom
    (mappedSubobjectIso F (C.weight.step a)).hom
    (mappedSubobjectIso F (D.weight.step a)).hom
    (F.map (cokernel.π (C.weight.gradedInclusion a)))
    (F.map (cokernel.π (D.weight.gradedInclusion a)))
    (godementMappedWeightLayer g a) (godementMappedCategoricalGradedMap g a)
    (F.map (g.weightMap a)) (F.map (g.gradedMap a)) hc hd hm hn hl
end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
