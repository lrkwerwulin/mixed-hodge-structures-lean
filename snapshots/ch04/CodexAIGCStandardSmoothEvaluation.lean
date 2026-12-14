import CodexAIGCStandardSmoothCoordinates
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open MvPolynomial

namespace CodexAIGC.AffineAnalyticPoints

variable {ι σ S : Type} [Fintype ι] [Fintype σ] [CommRing S] [Algebra ℂ S]

variable (P : Algebra.SubmersivePresentation ℂ S ι σ)

private theorem presentation_ker_le_aeval_ker {z : ι → ℂ}
    (hz : presentationRelationValues P z = 0) :
    RingHom.ker (MvPolynomial.aeval P.val).toRingHom ≤
      RingHom.ker (MvPolynomial.aeval (R := ℂ) z).toRingHom := by
  change RingHom.ker (MvPolynomial.aeval P.val) ≤ RingHom.ker (MvPolynomial.aeval (R := ℂ) z)
  rw [← P.toGenerators.ker_eq_ker_aeval_val, ← P.toPresentation.span_range_relation_eq_ker]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact RingHom.mem_ker.mpr (congrFun hz j)

/-- A common zero of the defining relations evaluates every element of
the presented algebra, by descent through the generator map. -/
def presentationEvaluation (z : ι → ℂ) (hz : presentationRelationValues P z = 0) :
    S →ₐ[ℂ] ℂ :=
  AlgHom.liftOfSurjective (MvPolynomial.aeval P.val) P.toGenerators.aeval_val_surjective
    (MvPolynomial.aeval z) (presentation_ker_le_aeval_ker P hz)

theorem presentationEvaluation_polynomial (z : ι → ℂ)
    (hz : presentationRelationValues P z = 0) (p : MvPolynomial ι ℂ) :
    presentationEvaluation P z hz (MvPolynomial.aeval P.val p) = MvPolynomial.eval z p :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem presentationPoint_presentationEvaluation (z : ι → ℂ)
    (hz : presentationRelationValues P z = 0) :
    presentationPoint P (presentationEvaluation P z hz) = z := by
  funext k
  have h := presentationEvaluation_polynomial P z hz (MvPolynomial.X k)
  change presentationEvaluation P z hz (P.val k) = z k
  simpa only [aeval_X, eval_X] using h

theorem presentationEvaluation_eq_of_point_eq {e : S →ₐ[ℂ] ℂ} {z : ι → ℂ}
    (h : presentationPoint P e = z) (hz : presentationRelationValues P z = 0) :
    presentationEvaluation P z hz = e := by
  ext a
  obtain ⟨p, rfl⟩ := P.toGenerators.aeval_val_surjective a
  rw [presentationEvaluation_polynomial, ← h]
  change MvPolynomial.aeval (presentationPoint P e) p = (e.comp (MvPolynomial.aeval P.val)) p
  rw [MvPolynomial.comp_aeval]
  rfl

/-- The complex points of the presentation are exactly the common zeros
of its defining equations in the generator coordinates. -/
def presentationPointEquiv :
    (S →ₐ[ℂ] ℂ) ≃ {z : ι → ℂ // presentationRelationValues P z = 0} where
  toFun v := ⟨presentationPoint P v, presentationRelationValues_at_point P v⟩
  invFun z := presentationEvaluation P z.val z.property
  left_inv _ := presentationEvaluation_eq_of_point_eq P rfl _
  right_inv z := Subtype.ext (presentationPoint_presentationEvaluation P z.val z.property)

variable (e : S →ₐ[ℂ] ℂ)

/-- The open set of free coordinates for which the slice of the inverse
coordinate chart is defined. -/
def presentationParameterDomain : Set (FreeCoordinate P.map → ℂ) :=
  (fun w => (w, (0 : σ → ℂ))) ⁻¹' (presentationLocalCoordinates P e).target

theorem isOpen_presentationParameterDomain :
    IsOpen (presentationParameterDomain P e) :=
  (presentationLocalCoordinates P e).open_target.preimage
    (continuous_id.prodMk continuous_const)

theorem zero_mem_presentationParameterDomain : 0 ∈ presentationParameterDomain P e :=
  zero_mem_localCoordinates_target P e

private theorem presentationZeroLocusParam_relations
    (w : presentationParameterDomain P e) :
    presentationRelationValues P (presentationZeroLocusParam P e w.val) = 0 :=
  congrArg Prod.snd (presentationZeroLocusParam_correct P e w.property).2

/-- The local free coordinates give a family of actual ℂ-algebra maps
from the presented algebra to ℂ. -/
def presentationParameterEvaluation (w : presentationParameterDomain P e) : S →ₐ[ℂ] ℂ :=
  presentationEvaluation P (presentationZeroLocusParam P e w.val)
    (presentationZeroLocusParam_relations P e w)

theorem presentationParameterEvaluation_at_zero :
    presentationParameterEvaluation P e ⟨0, zero_mem_presentationParameterDomain P e⟩ = e := by
  apply presentationEvaluation_eq_of_point_eq
  exact (by
    have h := presentationZeroLocusParam_unique P e
      (presentationPoint_mem_localCoordinates_source P e) (presentationRelationValues_at_point P e)
    rw [presentationCoordinates_at_point] at h
    exact h.symm)

theorem continuous_presentationParameterEvaluation (a : S) :
    Continuous fun w : presentationParameterDomain P e => presentationParameterEvaluation P e w a := by
  obtain ⟨p, rfl⟩ := P.toGenerators.aeval_val_surjective a
  have hparam : Continuous
      (fun w : presentationParameterDomain P e => presentationZeroLocusParam P e w.val) := by
    let j : presentationParameterDomain P e → (FreeCoordinate P.map → ℂ) × (σ → ℂ) :=
      fun w => (w.val, 0)
    have hj : Continuous j := continuous_subtype_val.prodMk continuous_const
    have hrange : Set.MapsTo j Set.univ (presentationLocalCoordinates P e).target :=
      fun w _ => w.property
    rw [← continuousOn_univ]
    exact (presentationLocalCoordinates P e).continuousOn_symm.comp hj.continuousOn hrange
  have hp : Continuous (fun z : ι → ℂ => MvPolynomial.eval z p) :=
    continuous_iff_continuousAt.mpr (fun z =>
      (hasStrictFDerivAt_polynomialEvaluation p z).continuousAt)
  have hfun : (fun w : presentationParameterDomain P e =>
      presentationParameterEvaluation P e w (MvPolynomial.aeval P.val p)) =
      (fun z : ι → ℂ => MvPolynomial.eval z p) ∘
        (fun w : presentationParameterDomain P e => presentationZeroLocusParam P e w.val) := by
    funext w
    exact presentationEvaluation_polynomial P _ _ p
  rw [hfun]
  exact hp.comp hparam

/-- The parameter topology is precisely the topology induced by evaluating
elements of the presented algebra. -/
theorem isEmbedding_presentationParameterEvaluation :
    Topology.IsEmbedding
      (fun w : presentationParameterDomain P e => fun a : S =>
        presentationParameterEvaluation P e w a) := by
  let encode (w : presentationParameterDomain P e) : S → ℂ :=
    fun a => presentationParameterEvaluation P e w a
  let read (v : S → ℂ) (k : FreeCoordinate P.map) : ℂ :=
    v (P.val k.val) - e (P.val k.val)
  have hread : Continuous read := continuous_pi (fun k =>
    (continuous_apply (P.val k.val)).sub continuous_const)
  have hencode : Continuous encode := continuous_pi
    (continuous_presentationParameterEvaluation P e)
  have hcomp : read ∘ encode = (Subtype.val
      : presentationParameterDomain P e → (FreeCoordinate P.map → ℂ)) := by
    funext w k
    have hparam := congrArg Prod.fst (presentationZeroLocusParam_correct P e w.property).2
    have hpt := presentationPoint_presentationEvaluation P
      (presentationZeroLocusParam P e w.val) (presentationZeroLocusParam_relations P e w)
    have hgen := congrFun hpt k.val
    change presentationParameterEvaluation P e w (P.val k.val) =
      presentationZeroLocusParam P e w.val k.val at hgen
    change presentationParameterEvaluation P e w (P.val k.val) - e (P.val k.val) = w.val k
    rw [hgen]
    exact congrFun hparam k
  exact Topology.IsEmbedding.of_comp hencode hread (hcomp.symm ▸ Topology.IsEmbedding.subtypeVal)

theorem analyticAt_presentationEvaluation_family (a : S) :
    ∃ F : (FreeCoordinate P.map → ℂ) → ℂ,
      AnalyticAt ℂ F 0 ∧ ∀ w : presentationParameterDomain P e,
        presentationParameterEvaluation P e w a = F w.val := by
  obtain ⟨p, rfl⟩ := P.toGenerators.aeval_val_surjective a
  let F : (FreeCoordinate P.map → ℂ) → ℂ :=
    fun w => MvPolynomial.eval (presentationZeroLocusParam P e w) p
  have hparam := analyticAt_presentationZeroLocusParam P e
  have hF : AnalyticAt ℂ F 0 :=
    AnalyticAt.aeval_mvPolynomial (fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).analyticAt
        (presentationZeroLocusParam P e 0)).comp hparam) p
  exact ⟨F, hF, fun w => presentationEvaluation_polynomial P _ _ p⟩

#print axioms isEmbedding_presentationParameterEvaluation
#print axioms analyticAt_presentationEvaluation_family
#print axioms presentationEvaluation_polynomial
#print axioms presentationPoint_presentationEvaluation
#print axioms presentationEvaluation_eq_of_point_eq
#print axioms presentationPointEquiv
#print axioms isOpen_presentationParameterDomain
#print axioms zero_mem_presentationParameterDomain
#print axioms presentationParameterEvaluation_at_zero
#print axioms continuous_presentationParameterEvaluation

end CodexAIGC.AffineAnalyticPoints
