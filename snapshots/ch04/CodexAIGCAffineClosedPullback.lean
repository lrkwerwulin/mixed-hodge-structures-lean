import CodexAIGCClosedImmersionAnalyticRange
import CodexAIGCLocalizedAnalyticEvaluation

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable {X Y : SmoothVariety} (f : VarietyMorphism X Y)
variable (d : AffineAnalyticChart Y.toBase Y.analytic Y.points)

/-- The affine inverse image of a target chart under a closed immersion. -/
structure AffineClosedPullback where
  ideal : Ideal (chartRing d)
  embedding : Spec (CommRingCat.of (chartRing d ⧸ ideal)) ⟶ X.scheme
  isOpenImmersion : IsOpenImmersion embedding
  square : embedding ≫ f.algebraic =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ideal)) ≫ d.embedding
  vanishing : ∀ (y : d.domain), y.val ∈ Set.range f.analyticMap →
    ∀ a ∈ ideal, d.evaluation y a = 0

theorem nonempty_affineClosedPullback [IsClosedImmersion f.algebraic] :
    Nonempty (AffineClosedPullback f d) := by
  obtain ⟨I, E, hE, hZ⟩ := closedImmersion_analyticRange_chartIdeal f d
  letI : IsOpenImmersion d.embedding := d.openImmersion
  let g := E.inv ≫ pullback.fst f.algebraic d.embedding
  have hsq : g ≫ f.algebraic =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ d.embedding := by
    change (E.inv ≫ pullback.fst f.algebraic d.embedding) ≫ f.algebraic = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hE, E.inv_hom_id_assoc]
  have hg : IsOpenImmersion g :=
    inferInstanceAs (IsOpenImmersion (E.inv ≫ pullback.fst f.algebraic d.embedding))
  refine ⟨⟨I, g, hg, hsq, ?_⟩⟩
  intro y hy
  have h : y ∈ {z : d.domain | z.val ∈ Set.range f.analyticMap} := hy
  rw [hZ] at h
  exact h

variable {f d} (C : AffineClosedPullback f d)

abbrev closedPullbackRing := chartRing d ⧸ C.ideal

abbrev targetQuotientMap : chartRing d →ₐ[ℂ] closedPullbackRing C :=
  Ideal.Quotient.mkₐ ℂ C.ideal

theorem targetQuotientMap_surjective : Function.Surjective (targetQuotientMap C) :=
  Ideal.Quotient.mkₐ_surjective ℂ C.ideal

abbrev closedPullbackDomain := {z : X.analytic.space // f.analyticMap z ∈ d.domain}

abbrev closedPullbackTargetPoint (z : closedPullbackDomain (f := f) (d := d)) : d.domain :=
  ⟨f.analyticMap z.val, z.property⟩

/-- A complex point of the source above the target chart evaluates the
quotient ring by descent of the target evaluation. -/
def closedPullbackEvaluation (z : closedPullbackDomain (f := f) (d := d)) :
    closedPullbackRing C →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ C.ideal (d.evaluation (closedPullbackTargetPoint z))
    (C.vanishing _ ⟨z.val, rfl⟩)

theorem closedPullbackEvaluation_apply_quotient
    (z : closedPullbackDomain (f := f) (d := d)) (a : chartRing d) :
    closedPullbackEvaluation C z (targetQuotientMap C a) =
      d.evaluation (closedPullbackTargetPoint z) a :=
  DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp C.ideal
    (d.evaluation (closedPullbackTargetPoint z)) (C.vanishing _ ⟨z.val, rfl⟩)) a

private theorem affinePoint_comp_algHom {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (u : A →ₐ[ℂ] B) (e : B →ₐ[ℂ] ℂ) :
    (affinePoint B e).val ≫ Spec.map (CommRingCat.ofHom u.toRingHom) =
      (affinePoint A (e.comp u)).val := by
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom u.toRingHom) =
    Spec.map (CommRingCat.ofHom ((e.comp u).toRingHom))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

private theorem closedPullbackEvaluation_projection
    (z : closedPullbackDomain (f := f) (d := d)) :
    (affinePoint (closedPullbackRing C) (closedPullbackEvaluation C z)).val ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk C.ideal)) =
      (affinePoint (chartRing d) (d.evaluation (closedPullbackTargetPoint z))).val := by
  let u := targetQuotientMap C
  let e := closedPullbackEvaluation C z
  let y := d.evaluation (closedPullbackTargetPoint z)
  have he : e.comp u = y := AlgHom.ext (closedPullbackEvaluation_apply_quotient C z)
  have hp := affinePoint_comp_algHom (A := chartRing d) (B := closedPullbackRing C) u e
  exact hp.trans (congrArg (fun ℓ : chartRing d →ₐ[ℂ] ℂ => (affinePoint (chartRing d) ℓ).val) he)

theorem closedPullbackEvaluation_point [IsClosedImmersion f.algebraic]
    (z : closedPullbackDomain (f := f) (d := d)) :
    (affinePoint (closedPullbackRing C) (closedPullbackEvaluation C z)).val ≫ C.embedding =
      (X.points z.val).val := by
  let p := (affinePoint (closedPullbackRing C) (closedPullbackEvaluation C z)).val
  let q := (affinePoint (chartRing d) (d.evaluation (closedPullbackTargetPoint z))).val
  let π : Spec (CommRingCat.of (closedPullbackRing C)) ⟶ Spec (CommRingCat.of (chartRing d)) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk C.ideal))
  have hq : p ≫ π = q := closedPullbackEvaluation_projection C z
  have hy : q ≫ d.embedding = (Y.points (f.analyticMap z.val)).val :=
    (d.point_compatibility (closedPullbackTargetPoint z)).symm
  change p ≫ C.embedding = (X.points z.val).val
  apply (cancel_mono f.algebraic).mp
  calc
    (p ≫ C.embedding) ≫ f.algebraic = (p ≫ π) ≫ d.embedding := by
      simp only [Category.assoc, C.square, π]
    _ = q ≫ d.embedding := by rw [hq]
    _ = _ := hy.trans (f.point_compatibility z.val)

#print axioms nonempty_affineClosedPullback
#print axioms targetQuotientMap_surjective
#print axioms closedPullbackEvaluation_apply_quotient
#print axioms closedPullbackEvaluation_point

end CodexAIGC.AffineAnalyticPoints
