import CodexAIGCTorusAffinePresentation
import CodexAIGCTorusAnalyticEvaluation
import CodexAIGCAffineAnalyticPoints
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.AffineAnalyticPoints
open CodexAIGC.TorusLaurentCoordinates CodexAIGC.TorusAffinePresentation

namespace CodexAIGC.TwoTorusSmoothVariety

attribute [local instance] Classical.propDecidable

private abbrev manifold := TorusAnalyticAtlas.manifold
private abbrev base := toComplexBase LocalizedRing

private def pointEquiv : manifold.space ≃ ComplexPoint base :=
  TorusAnalyticEvaluation.evaluationEquiv.trans (affinePointEquiv LocalizedRing)

private abbrev domain : Opens manifold.space := ⊤

private def evaluation (x : domain) : CoordinateRing →ₐ[ℂ] ℂ :=
  (TorusAnalyticEvaluation.evaluation x.val).comp quotientLocalizedEquiv.toAlgHom

private theorem evaluation_bijective : Function.Bijective evaluation := by
  let e : domain ≃ TorusAnalyticAtlas.Torus :=
    ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun x => Subtype.ext rfl, fun _ => rfl⟩
  let h : (LocalizedRing →ₐ[ℂ] ℂ) ≃ (CoordinateRing →ₐ[ℂ] ℂ) :=
    ⟨fun f => f.comp quotientLocalizedEquiv.toAlgHom,
      fun f => f.comp quotientLocalizedEquiv.symm.toAlgHom,
      fun f => AlgHom.ext (fun a => congrArg f (quotientLocalizedEquiv.apply_symm_apply a)),
      fun f => AlgHom.ext (fun a => congrArg f (quotientLocalizedEquiv.symm_apply_apply a))⟩
  exact ((e.trans TorusAnalyticEvaluation.evaluationEquiv).trans h).bijective

private theorem evaluation_embedding :
    IsEmbedding (fun x : domain => fun a : CoordinateRing => evaluation x a) := by
  let F := fun x : domain => fun a : CoordinateRing => evaluation x a
  let G := fun p : CoordinateRing → ℂ => fun i : Fin 2 => p (coordinate i.castSucc)
  have hF : Continuous F := continuous_pi (fun a =>
    (TorusAnalyticEvaluation.continuous_evaluation (quotientLocalizedEquiv a)).comp continuous_subtype_val)
  have hG : Continuous G := continuous_pi fun i => continuous_apply (coordinate i.castSucc)
  have h : G ∘ F = fun x : domain => x.val.val := by
    funext x i
    change TorusAnalyticEvaluation.evaluation x.val (quotientLocalizedEquiv (coordinate i.castSucc)) =
      x.val.val i
    rw [quotientLocalizedEquiv_variable, TorusAnalyticEvaluation.evaluation_X]
  have he : IsEmbedding (G ∘ F) := by
    rw [h]
    exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  exact IsEmbedding.of_comp hF hG he

private def embedding : Spec (CommRingCat.of CoordinateRing) ⟶ Spec (CommRingCat.of LocalizedRing) :=
  Spec.map (CommRingCat.ofHom quotientLocalizedEquiv.symm.toAlgHom.toRingHom)

private theorem embedding_over : embedding ≫ base = toComplexBase CoordinateRing := by
  change Spec.map (CommRingCat.ofHom quotientLocalizedEquiv.symm.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ LocalizedRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ CoordinateRing))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom (quotientLocalizedEquiv.symm.toAlgHom.toRingHom.comp
      (algebraMap ℂ LocalizedRing))) = Spec.map (CommRingCat.ofHom (algebraMap ℂ CoordinateRing))
  exact congrArg (fun h : ℂ →+* CoordinateRing => Spec.map (CommRingCat.ofHom h))
    (RingHom.ext (fun z => quotientLocalizedEquiv.symm.commutes z))

private theorem embedding_point (x : domain) :
    (pointEquiv x.val).val = Spec.map (CommRingCat.ofHom (evaluation x).toRingHom) ≫ embedding := by
  change Spec.map (CommRingCat.ofHom (TorusAnalyticEvaluation.evaluation x.val).toRingHom) =
    Spec.map (CommRingCat.ofHom (evaluation x).toRingHom) ≫
      Spec.map (CommRingCat.ofHom quotientLocalizedEquiv.symm.toAlgHom.toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun h : LocalizedRing →+* ℂ => Spec.map (CommRingCat.ofHom h))
  apply RingHom.ext
  intro a
  exact congrArg (TorusAnalyticEvaluation.evaluation x.val)
    (quotientLocalizedEquiv.apply_symm_apply a).symm

private theorem regular_analytic (a : CoordinateRing) (e : Chart manifold) :
    AnalyticOnNhd ℂ (fun z =>
      if h : e.val.symm z ∈ domain then evaluation ⟨e.val.symm z, h⟩ a else 0)
      (chartDomain manifold domain e) := by
  intro z hz
  have he := TorusAnalyticAtlas.analyticAt_coordinates_in_chart e hz.1
  have ha := TorusAnalyticEvaluation.analyticAt_evaluation he (quotientLocalizedEquiv a)
  exact ha.congr (Filter.Eventually.of_forall fun w => by
    have hw : e.val.symm w ∈ domain := trivial
    change evaluation ⟨e.val.symm w, hw⟩ a =
      (if h : e.val.symm w ∈ domain then evaluation ⟨e.val.symm w, h⟩ a else 0)
    rw [dif_pos hw])

private def affineChart : AffineAnalyticChart base manifold pointEquiv where
  ambient := 3
  relations := relations
  embedding := embedding
  openImmersion := by
    change IsOpenImmersion (Spec.map quotientLocalizedEquiv.symm.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  over := embedding_over
  domain := domain
  evaluation := evaluation
  evaluation_bijective := evaluation_bijective
  euclideanTopology := evaluation_embedding
  point_compatibility := embedding_point
  holomorphic_regular := regular_analytic

/-- A smooth complex variety with its original affine chart and the
two-dimensional complex torus as its analytic manifold. -/
def variety : SmoothVariety := by
  classical
  letI : Algebra.Smooth ℂ PolynomialRing := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth PolynomialRing LocalizedRing :=
    Algebra.Smooth.of_isLocalization_Away denominator
  letI : Algebra.Smooth ℂ LocalizedRing := Algebra.Smooth.comp ℂ PolynomialRing LocalizedRing
  letI : Smooth base := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  exact {
    scheme := Spec (CommRingCat.of LocalizedRing)
    toBase := base
    smooth := inferInstance
    finiteType := inferInstance
    separated := inferInstance
    analytic := manifold
    points := pointEquiv
    affineCover := {affineChart}
    affine_covers := fun x => ⟨affineChart, Finset.mem_singleton_self _, trivial⟩
  }

def schemeIso : variety.scheme ≅ Spec (CommRingCat.of LaurentRing) :=
  Scheme.Spec.mapIso localizedLaurentEquiv.symm.toRingEquiv.toCommRingCatIso.op

theorem dimension : variety.analytic.dimension = 2 := rfl

#print axioms variety
#print axioms schemeIso
#print axioms dimension

end CodexAIGC.TwoTorusSmoothVariety
