import CodexAIGCStandardSmoothChartFamily

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (r : chartRing c)

abbrev PrincipalChartDomain := {y : c.domain // c.evaluation y r ≠ 0}

private abbrev principalEvaluation (y : PrincipalChartDomain c r) :
    Localization.Away r →ₐ[ℂ] ℂ :=
  principalChartEvaluation c r y.val y.property

private def restrictPrincipalEvaluation (d : Localization.Away r →ₐ[ℂ] ℂ) :
    chartRing c →ₐ[ℂ] ℂ :=
  d.comp (IsScalarTower.toAlgHom ℂ (chartRing c) (Localization.Away r))

private theorem restrict_principalEvaluation (y : PrincipalChartDomain c r) :
    restrictPrincipalEvaluation c r (principalEvaluation c r y) = c.evaluation y.val := by
  ext a
  exact DFunLike.congr_fun (localizedEvaluation_comp (chartRing c) c.evaluation r y) a

private theorem restrictPrincipalEvaluation_injective :
    Function.Injective (restrictPrincipalEvaluation c r) := by
  intro d f h
  have heq : d.toRingHom = f.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers r) (congrArg AlgHom.toRingHom h)
  exact AlgHom.ext (fun a => DFunLike.congr_fun heq a)

private def pointOfRestrictedEvaluation (d : Localization.Away r →ₐ[ℂ] ℂ) : c.domain :=
  (Equiv.ofBijective c.evaluation c.evaluation_bijective).symm
    (restrictPrincipalEvaluation c r d)

private theorem evaluation_pointOfRestrictedEvaluation (d : Localization.Away r →ₐ[ℂ] ℂ) :
    c.evaluation (pointOfRestrictedEvaluation c r d) = restrictPrincipalEvaluation c r d :=
  (Equiv.ofBijective c.evaluation c.evaluation_bijective).apply_symm_apply _

private def principalPoint (d : Localization.Away r →ₐ[ℂ] ℂ) : PrincipalChartDomain c r :=
  ⟨pointOfRestrictedEvaluation c r d, by
    rw [evaluation_pointOfRestrictedEvaluation]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).map
      d.toRingHom).ne_zero⟩

/-- The original principal open of complex points corresponds exactly to
the complex evaluations of the localized coordinate algebra. -/
def principalEvaluationEquiv : PrincipalChartDomain c r ≃ (Localization.Away r →ₐ[ℂ] ℂ) where
  toFun := principalEvaluation c r
  invFun := principalPoint c r
  left_inv y := by
    apply Subtype.ext
    apply c.evaluation_bijective.1
    change c.evaluation (pointOfRestrictedEvaluation c r (principalEvaluation c r y)) =
      c.evaluation y.val
    rw [evaluation_pointOfRestrictedEvaluation, restrict_principalEvaluation]
  right_inv d := by
    apply restrictPrincipalEvaluation_injective c r
    rw [restrict_principalEvaluation]
    exact evaluation_pointOfRestrictedEvaluation c r d

theorem principalEvaluationEquiv_symm_point (d : Localization.Away r →ₐ[ℂ] ℂ) :
    (X.points ((principalEvaluationEquiv c r).symm d).val.val).val =
      (affinePoint (Localization.Away r) d).val ≫ principalChartEmbedding c r := by
  let y := (principalEvaluationEquiv c r).symm d
  have hres : c.evaluation y.val = restrictPrincipalEvaluation c r d :=
    evaluation_pointOfRestrictedEvaluation c r d
  have hc := c.point_compatibility y.val
  rw [hres] at hc
  change (X.points y.val.val).val =
    Spec.map (CommRingCat.ofHom ((restrictPrincipalEvaluation c r d).toRingHom)) ≫ c.embedding at hc
  rw [hc]
  change Spec.map (CommRingCat.ofHom
      (d.toRingHom.comp (algebraMap (chartRing c) (Localization.Away r)))) ≫ c.embedding =
    Spec.map (CommRingCat.ofHom d.toRingHom) ≫ principalChartEmbedding c r
  rw [principalChartEmbedding, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem continuous_principalEvaluationEquiv (b : Localization.Away r) :
    Continuous (fun y : PrincipalChartDomain c r => principalEvaluationEquiv c r y b) := by
  have h (a : chartRing c) : Continuous (fun y : c.domain => c.evaluation y a) :=
    (continuous_apply a).comp c.euclideanTopology.continuous
  exact continuous_localizedEvaluation (chartRing c) c.evaluation r h b

theorem isOpenEmbedding_principalChartDomain :
    IsOpenEmbedding (fun y : PrincipalChartDomain c r => y.val.val) := by
  have hc : Continuous (fun y : c.domain => c.evaluation y r) :=
    (continuous_apply r).comp c.euclideanTopology.continuous
  have ho : IsOpen {y : c.domain | c.evaluation y r ≠ 0} :=
    (isClosed_eq hc continuous_const).isOpen_compl
  exact c.domain.isOpenEmbedding'.comp ho.isOpenEmbedding_subtypeVal

#print axioms principalEvaluationEquiv
#print axioms principalEvaluationEquiv_symm_point
#print axioms continuous_principalEvaluationEquiv
#print axioms isOpenEmbedding_principalChartDomain

end CodexAIGC.AffineAnalyticPoints
