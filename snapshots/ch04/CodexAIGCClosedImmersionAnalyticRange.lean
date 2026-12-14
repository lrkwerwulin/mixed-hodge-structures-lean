import CodexAIGCAffineAnalyticPoints
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable {X Y : SmoothVariety} (f : VarietyMorphism X Y)

theorem quotient_over_complex {A : Type} [CommRing A] [Algebra ℂ A] (I : Ideal A) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ toComplexBase A =
      toComplexBase (A ⧸ I) := by
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (A ⧸ I)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

variable (c : AffineAnalyticChart Y.toBase Y.analytic Y.points)

private theorem complexPoint_lifts_iff
    (x : c.domain) (p : ComplexPoint (toComplexBase (chartRing c)))
    (hx : p.val ≫ c.embedding = (Y.points x.val).val) :
    (∃ a : complexBase ⟶ pullback f.algebraic c.embedding,
      a ≫ pullback.snd f.algebraic c.embedding = p.val) ↔
      x.val ∈ Set.range f.analyticMap := by
  constructor
  · rintro ⟨a, ha⟩
    let l := a ≫ pullback.fst f.algebraic c.embedding
    have hl : l ≫ f.algebraic = (Y.points x.val).val := by
      change (a ≫ pullback.fst f.algebraic c.embedding) ≫ f.algebraic = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, ha, hx]
    have hb : l ≫ X.toBase = 𝟙 _ := by
      rw [← f.over, ← Category.assoc, hl]
      exact (Y.points x.val).property
    let z := X.points.symm ⟨l, hb⟩
    refine ⟨z, Y.points.injective (Subtype.ext ?_)⟩
    have hz : X.points z = ⟨l, hb⟩ := X.points.apply_symm_apply _
    rw [f.point_compatibility, hz]
    exact hl
  · rintro ⟨z, hz⟩
    have hl : (X.points z).val ≫ f.algebraic = p.val ≫ c.embedding := by
      rw [← f.point_compatibility, hz, hx]
    exact ⟨pullback.lift (X.points z).val p.val hl, pullback.lift_snd _ _ _⟩

/-- On each chart the analytic image of the original closed immersion is
the zero set of the ideal defining its algebraic base change. -/
theorem closedImmersion_analyticRange_chartIdeal [IsClosedImmersion f.algebraic] :
    ∃ (I : Ideal (chartRing c))
      (E : pullback f.algebraic c.embedding ≅ Spec (CommRingCat.of (chartRing c ⧸ I))),
      pullback.snd f.algebraic c.embedding =
          E.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ∧
        {x : c.domain | x.val ∈ Set.range f.analyticMap} =
          {x : c.domain | ∀ a ∈ I, c.evaluation x a = 0} := by
  let A := chartRing c
  let s := pullback.snd f.algebraic c.embedding
  letI : IsClosedImmersion s := inferInstanceAs
    (IsClosedImmersion (pullback.snd f.algebraic c.embedding))
  obtain ⟨I, E, hE⟩ := (IsClosedImmersion.Spec_iff (f := s)).1 inferInstance
  refine ⟨I, E, hE, ?_⟩
  ext x
  let p := affinePoint A (c.evaluation x)
  have hp : p.val ≫ c.embedding = (Y.points x.val).val := (c.point_compatibility x).symm
  change x.val ∈ Set.range f.analyticMap ↔ ∀ a ∈ I, c.evaluation x a = 0
  rw [← complexPoint_lifts_iff f c x p hp]
  change (∃ a : complexBase ⟶ pullback f.algebraic c.embedding, a ≫ s = p.val) ↔ _
  rw [affinePoint_factors_quotient_iff A (c.evaluation x) I |>.symm]
  constructor
  · rintro ⟨a, ha⟩
    let q := a ≫ E.hom
    have hq : q ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = p.val := by
      change (a ≫ E.hom) ≫ _ = _
      rw [Category.assoc, ← hE, ha]
    have hbase : q ≫ toComplexBase (A ⧸ I) = 𝟙 _ := by
      rw [← quotient_over_complex I, ← Category.assoc, hq]
      exact p.property
    exact ⟨⟨q, hbase⟩, hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨q.val ≫ E.inv, ?_⟩
    rw [Category.assoc, hE, E.inv_hom_id_assoc]
    exact hq

/-- The image of a closed immersion on the actual analytic spaces is
closed. The proof uses the native affine quotient description. -/
theorem closedImmersion_analyticRange_closed [IsClosedImmersion f.algebraic] :
    IsClosed (Set.range f.analyticMap) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro y hy
  obtain ⟨c, _, hyc⟩ := Y.affine_covers y
  obtain ⟨I, _, _, hI⟩ := closedImmersion_analyticRange_chartIdeal f c
  let T : Set c.domain := {x | x.val ∈ Set.range f.analyticMap}
  have hT : IsClosed T := by
    change IsClosed {x : c.domain | x.val ∈ Set.range f.analyticMap}
    rw [hI]
    exact isClosed_chartVanishing c I
  let W : Set Y.analytic.space := Subtype.val '' Tᶜ
  have hW : IsOpen W :=
    c.domain.2.isOpenEmbedding_subtypeVal.isOpenMap _ hT.isOpen_compl
  have hyW : y ∈ W := ⟨⟨y, hyc⟩, hy, rfl⟩
  exact Filter.mem_of_superset (hW.mem_nhds hyW) (by rintro _ ⟨x, hx, rfl⟩; exact hx)

theorem closedImmersion_analyticMap_injective [IsClosedImmersion f.algebraic] :
    Function.Injective f.analyticMap :=
  analyticMap_injective_of_mono f

#print axioms closedImmersion_analyticRange_chartIdeal
#print axioms closedImmersion_analyticRange_closed
#print axioms closedImmersion_analyticMap_injective

end CodexAIGC.AffineAnalyticPoints
