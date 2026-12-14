import CodexAIGCPrincipalChartPoints
import CodexAIGCPrincipalChartRegularity

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (r : chartRing c)
variable {ι σ : Type} [Fintype ι] [Fintype σ]
variable (P : Algebra.SubmersivePresentation ℂ (Localization.Away r) ι σ)
variable (x : c.domain) (hx : c.evaluation x r ≠ 0)

private abbrev baseEvaluation : Localization.Away r →ₐ[ℂ] ℂ :=
  principalChartEvaluation c r x hx

private abbrev Parameters : Set (FreeCoordinate P.map → ℂ) :=
  presentationParameterDomain P (baseEvaluation c r x hx)

/-- The part of the principal open whose generator values are in the
source of the local inverse function theorem. -/
def standardSmoothImageDomain : Set (PrincipalChartDomain c r) :=
  (presentationPoint P ∘ principalEvaluationEquiv c r) ⁻¹'
    (presentationLocalCoordinates P (baseEvaluation c r x hx)).source

omit [Fintype ι] in
private theorem continuous_chartGeneratorValues :
    Continuous (presentationPoint P ∘ principalEvaluationEquiv c r) :=
  continuous_pi (fun j => continuous_principalEvaluationEquiv c r (P.val j))

theorem isOpen_standardSmoothImageDomain : IsOpen (standardSmoothImageDomain c r P x hx) :=
  (presentationLocalCoordinates P (baseEvaluation c r x hx)).open_source.preimage
    (continuous_chartGeneratorValues c r P)

private def imageIntoSpace (y : standardSmoothImageDomain c r P x hx) : X.analytic.space :=
  y.val.val.val

private theorem isOpenEmbedding_imageIntoSpace :
    IsOpenEmbedding (imageIntoSpace c r P x hx) :=
  (isOpenEmbedding_principalChartDomain c r).comp
    (isOpen_standardSmoothImageDomain c r P x hx).isOpenEmbedding_subtypeVal

private theorem point_parameterEvaluation (w : Parameters c r P x hx) :
    presentationPoint P (presentationParameterEvaluation P (baseEvaluation c r x hx) w) =
      presentationZeroLocusParam P (baseEvaluation c r x hx) w.val := by
  unfold presentationParameterEvaluation
  exact presentationPoint_presentationEvaluation P _ _

private def parameterIntoImage (w : Parameters c r P x hx) :
    standardSmoothImageDomain c r P x hx :=
  ⟨(principalEvaluationEquiv c r).symm
      (presentationParameterEvaluation P (baseEvaluation c r x hx) w), by
    let E := principalEvaluationEquiv c r
    let e := baseEvaluation c r x hx
    change presentationPoint P (E (E.symm (presentationParameterEvaluation P e w))) ∈
      (presentationLocalCoordinates P e).source
    rw [E.apply_symm_apply, point_parameterEvaluation c r P x hx]
    exact (presentationZeroLocusParam_correct P e w.property).1⟩

private theorem parameterIntoImage_evaluation (w : Parameters c r P x hx) :
    principalEvaluationEquiv c r (parameterIntoImage c r P x hx w).val =
      presentationParameterEvaluation P (baseEvaluation c r x hx) w :=
  (principalEvaluationEquiv c r).apply_symm_apply _

/-- The local inverse on the principal open is evaluation at the free
generators, centered at the base evaluation. -/
def standardSmoothRead (y : standardSmoothImageDomain c r P x hx) :
    Parameters c r P x hx :=
  let e := baseEvaluation c r x hx
  let d := principalEvaluationEquiv c r y.val
  let a := presentationCoordinates P e (presentationPoint P d)
  ⟨a.1, by
    have h : a ∈ (presentationLocalCoordinates P e).target := by
      change presentationCoordinates P e (presentationPoint P d) ∈ _
      rw [← presentationLocalCoordinates_apply]
      exact (presentationLocalCoordinates P e).map_source y.property
    have ha : a = (a.1, (0 : σ → ℂ)) := Prod.ext rfl (presentationRelationValues_at_point P d)
    change (a.1, (0 : σ → ℂ)) ∈ (presentationLocalCoordinates P e).target
    rw [← ha]
    exact h⟩

theorem standardSmoothRead_apply (y : standardSmoothImageDomain c r P x hx)
    (k : FreeCoordinate P.map) :
    (standardSmoothRead c r P x hx y).val k =
      principalEvaluationEquiv c r y.val (P.val k.val) -
        principalChartEvaluation c r x hx (P.val k.val) :=
  rfl

private theorem standardSmoothRead_leftInverse :
    Function.LeftInverse (standardSmoothRead c r P x hx) (parameterIntoImage c r P x hx) := by
  intro w
  apply Subtype.ext
  change (presentationCoordinates P (baseEvaluation c r x hx)
    (presentationPoint P (principalEvaluationEquiv c r (parameterIntoImage c r P x hx w).val))).1 =
      w.val
  rw [parameterIntoImage_evaluation, point_parameterEvaluation]
  exact congrArg Prod.fst (presentationZeroLocusParam_correct P (baseEvaluation c r x hx) w.property).2

private theorem standardSmoothRead_rightInverse :
    Function.RightInverse (standardSmoothRead c r P x hx) (parameterIntoImage c r P x hx) := by
  intro y
  apply Subtype.ext
  apply (principalEvaluationEquiv c r).injective
  rw [parameterIntoImage_evaluation]
  unfold presentationParameterEvaluation
  apply presentationEvaluation_eq_of_point_eq
  let e := baseEvaluation c r x hx
  let d := principalEvaluationEquiv c r y.val
  exact (presentationZeroLocusParam_unique P e y.property
    (presentationRelationValues_at_point P d)).symm

private theorem parameterIntoImage_agrees (w : Parameters c r P x hx) :
    imageIntoSpace c r P x hx (parameterIntoImage c r P x hx w) =
      standardSmoothChartFamily c r P x hx w := by
  apply X.points.injective
  apply Subtype.ext
  unfold standardSmoothChartFamily
  rw [affinePointFamily_point]
  exact principalEvaluationEquiv_symm_point c r _

private theorem continuous_parameterIntoImage :
    Continuous (parameterIntoImage c r P x hx) := by
  apply (isOpenEmbedding_imageIntoSpace c r P x hx).isEmbedding.isInducing.continuous_iff.mpr
  have h : imageIntoSpace c r P x hx ∘ parameterIntoImage c r P x hx =
      standardSmoothChartFamily c r P x hx := funext (parameterIntoImage_agrees c r P x hx)
  rw [h]
  exact continuous_standardSmoothChartFamily c r P x hx

private theorem continuous_standardSmoothRead :
    Continuous (standardSmoothRead c r P x hx) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  simp only [Function.comp_def, standardSmoothRead_apply]
  exact ((continuous_principalEvaluationEquiv c r (P.val k.val)).comp
    continuous_subtype_val).sub continuous_const

/-- The analytic parameter family, restricted to its open image, is a
homeomorphism onto the indicated open part of the original principal chart. -/
def standardSmoothChartHomeomorph :
    Parameters c r P x hx ≃ₜ standardSmoothImageDomain c r P x hx where
  toFun := parameterIntoImage c r P x hx
  invFun := standardSmoothRead c r P x hx
  left_inv := standardSmoothRead_leftInverse c r P x hx
  right_inv := standardSmoothRead_rightInverse c r P x hx
  continuous_toFun := continuous_parameterIntoImage c r P x hx
  continuous_invFun := continuous_standardSmoothRead c r P x hx

theorem standardSmoothChartHomeomorph_apply (w : Parameters c r P x hx) :
    (standardSmoothChartHomeomorph c r P x hx w).val.val.val =
      standardSmoothChartFamily c r P x hx w :=
  parameterIntoImage_agrees c r P x hx w

theorem isOpenEmbedding_standardSmoothChartFamily :
    IsOpenEmbedding (standardSmoothChartFamily c r P x hx) := by
  have h : imageIntoSpace c r P x hx ∘ standardSmoothChartHomeomorph c r P x hx =
      standardSmoothChartFamily c r P x hx := funext (parameterIntoImage_agrees c r P x hx)
  rw [← h]
  exact (isOpenEmbedding_imageIntoSpace c r P x hx).comp
    (standardSmoothChartHomeomorph c r P x hx).isOpenEmbedding

theorem isOpen_range_standardSmoothChartFamily :
    IsOpen (Set.range (standardSmoothChartFamily c r P x hx)) :=
  (isOpenEmbedding_standardSmoothChartFamily c r P x hx).isOpen_range

theorem basePoint_mem_range_standardSmoothChartFamily :
    x.val ∈ Set.range (standardSmoothChartFamily c r P x hx) :=
  ⟨⟨0, zero_mem_presentationParameterDomain P (baseEvaluation c r x hx)⟩,
    standardSmoothChartFamily_at_zero c r P x hx⟩

#print axioms isOpen_standardSmoothImageDomain
#print axioms standardSmoothRead_apply
#print axioms standardSmoothChartHomeomorph
#print axioms standardSmoothChartHomeomorph_apply
#print axioms isOpenEmbedding_standardSmoothChartFamily
#print axioms isOpen_range_standardSmoothChartFamily
#print axioms basePoint_mem_range_standardSmoothChartFamily

end CodexAIGC.AffineAnalyticPoints
