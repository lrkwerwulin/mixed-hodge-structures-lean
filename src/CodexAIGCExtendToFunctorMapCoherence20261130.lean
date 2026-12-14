import CodexAIGCExtendToFunctorMap

/-!
# Coherence of the existing extension/functor comparison

These identities are proved on the actual normalized components of
`ExtendToFunctorMap.map`.  At degrees outside the embedding, the source
is the existing zero extension.  No new comparison maps are chosen.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.ExtendToFunctorMap

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [HasZeroObject A] [HasZeroObject B] [HasZeroObject C]
  [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c')

/-- Precomposition uses the existing extension functor on the source. -/
@[reassoc]
theorem map_precomp (F : A ⥤ B) [F.PreservesZeroMorphisms]
    (L : HomologicalComplex A c) {K K' : HomologicalComplex B c}
    (v : K' ⟶ K) (u : K ⟶ (F.mapHomologicalComplex c).obj L) :
    extendMap v e ≫ map F L e u = map F L e (v ≫ u) := by
  simp only [map, extendMap_comp, Category.assoc]

/-- Composition of specified maps crossing two coefficient categories
is respected by the actual extension/functor comparison. -/
theorem map_cross_comp (F : A ⥤ B) (G : B ⥤ C)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (L : HomologicalComplex A c) (M : HomologicalComplex B c)
    (K : HomologicalComplex C c)
    (u : K ⟶ (G.mapHomologicalComplex c).obj M)
    (v : M ⟶ (F.mapHomologicalComplex c).obj L) :
    map (F ⋙ G) L e (u ≫ (G.mapHomologicalComplex c).map v) =
      map G M e u ≫ (G.mapHomologicalComplex c').map (map F L e v) := by
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, map_f,
      Functor.comp_map, Functor.map_comp, Category.assoc]
    have hcancel : G.map (M.extendXIso e (show e.f i = e.f i from rfl)).inv ≫
        G.map (M.extendXIso e (show e.f i = e.f i from rfl)).hom = 𝟙 _ :=
      (G.mapIso (M.extendXIso e (show e.f i = e.f i from rfl))).inv_hom_id
    simp only [reassoc_of% hcancel, Category.id_comp]
  · exact (K.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩)).eq_of_src _ _

/-- Postcomposition uses the original target map and its extension. -/
@[reassoc]
theorem map_postcomp (F : A ⥤ B) [F.PreservesZeroMorphisms]
    {L M : HomologicalComplex A c} {K : HomologicalComplex B c}
    (u : K ⟶ (F.mapHomologicalComplex c).obj L) (v : L ⟶ M) :
    map F L e u ≫ (F.mapHomologicalComplex c').map (extendMap v e) =
      map F M e (u ≫ (F.mapHomologicalComplex c).map v) := by
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, map_f,
      extendMap_f _ e rfl, Functor.map_comp, Category.assoc]
    have hcancel : F.map (L.extendXIso e (show e.f i = e.f i from rfl)).inv ≫
        F.map (L.extendXIso e (show e.f i = e.f i from rfl)).hom = 𝟙 _ :=
      (F.mapIso (L.extendXIso e (show e.f i = e.f i from rfl))).inv_hom_id
    simp only [reassoc_of% hcancel, Category.id_comp]
  · exact (K.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩)).eq_of_src _ _

/-- The identity comparison is fixed by the actual extension coordinates. -/
@[simp]
theorem map_identity (K : HomologicalComplex A c) :
    map (𝟭 A) K e (𝟙 K) = 𝟙 (K.extend e) := by
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [map_f, id_f, Functor.id_map, Category.id_comp, Iso.hom_inv_id]
  · exact (K.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩)).eq_of_src _ _

end CodexAIGC.ExtendToFunctorMap

#print axioms CodexAIGC.ExtendToFunctorMap.map_cross_comp
#print axioms CodexAIGC.ExtendToFunctorMap.map_identity
