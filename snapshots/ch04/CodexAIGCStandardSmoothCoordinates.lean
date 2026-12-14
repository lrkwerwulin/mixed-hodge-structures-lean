import CodexAIGCSubmersivePresentationDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open MvPolynomial ContinuousLinearMap
open scoped BigOperators

namespace CodexAIGC.AffineAnalyticPoints

variable {ι σ S : Type} [Fintype ι] [Fintype σ] [CommRing S] [Algebra ℂ S]

attribute [local instance] Classical.propDecidable

/-- The variable indices outside the Jacobian minor selected by the presentation. -/
def FreeCoordinate (i : σ → ι) := {k : ι // k ∉ Set.range i}

instance (i : σ → ι) : Fintype (FreeCoordinate i) :=
  by
    unfold FreeCoordinate
    exact Fintype.ofFinite _

private def restrictFree (i : σ → ι) : (ι → ℂ) →L[ℂ] (FreeCoordinate i → ℂ) :=
  ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj k.val)

private def liftFree (i : σ → ι) (w : FreeCoordinate i → ℂ) : ι → ℂ :=
  fun k => if h : k ∉ Set.range i then w ⟨k, h⟩ else 0

omit [Fintype ι] in
private theorem restrictFree_liftFree (i : σ → ι) (w : FreeCoordinate i → ℂ) :
    restrictFree i (liftFree i w) = w := by
  funext k
  change (if h : k.val ∉ Set.range i then w ⟨k.val, h⟩ else 0) = w k
  rw [dif_pos k.property]
  rfl

omit [Fintype ι] in
private theorem dependentVariables_at (i : σ → ι) (v : σ → ℂ) (k : ι) :
    dependentVariables i v k = ∑ j : σ, if i j = k then v j else 0 := by
  simp only [dependentVariables, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i j = k
  · simp [h]
  · simp [h]

omit [Fintype ι] in
private theorem dependentVariables_at_selected {i : σ → ι}
    (hi : Function.Injective i) (v : σ → ℂ) (j : σ) :
    dependentVariables i v (i j) = v j := by
  rw [dependentVariables_at, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    exact if_neg (fun h => hk (hi h))
  · simp

omit [Fintype ι] in
private theorem dependentVariables_at_free {i : σ → ι} (v : σ → ℂ)
    {k : ι} (hk : k ∉ Set.range i) : dependentVariables i v k = 0 := by
  rw [dependentVariables_at]
  exact Finset.sum_eq_zero (fun j _ => if_neg (fun h => hk ⟨j, h⟩))

omit [Fintype ι] in
private theorem restrictFree_dependentVariables (i : σ → ι) (v : σ → ℂ) :
    restrictFree i (dependentVariables i v) = 0 := by
  funext k
  exact dependentVariables_at_free v k.property

omit [Fintype ι] in
private theorem eq_dependentVariables_of_restrictFree_eq_zero {i : σ → ι}
    (hi : Function.Injective i) {v : ι → ℂ} (hv : restrictFree i v = 0) :
    v = dependentVariables i (v ∘ i) := by
  funext k
  by_cases hk : k ∈ Set.range i
  · obtain ⟨j, rfl⟩ := hk
    exact (dependentVariables_at_selected hi (v ∘ i) j).symm
  · rw [dependentVariables_at_free (v ∘ i) hk]
    exact congrFun hv ⟨k, hk⟩

variable (P : Algebra.SubmersivePresentation ℂ S ι σ) (e : S →ₐ[ℂ] ℂ)

/-- Apply the chosen complex point to each generator of the presentation. -/
def presentationPoint : ι → ℂ := fun k => e (P.val k)

/-- Evaluate the defining relations on the ambient affine coordinates. -/
def presentationRelationValues (z : ι → ℂ) : σ → ℂ :=
  fun j => MvPolynomial.eval z (P.relation j)

omit [Fintype ι] in
theorem presentationRelationValues_at_point :
    presentationRelationValues P (presentationPoint P e) = 0 := by
  funext j
  change MvPolynomial.aeval (presentationPoint P e) (P.relation j) = 0
  rw [show MvPolynomial.aeval (presentationPoint P e) =
        e.comp (MvPolynomial.aeval P.val) from (MvPolynomial.comp_aeval _ _).symm]
  exact (congrArg e (P.toPresentation.aeval_val_relation j)).trans (map_zero e)

private def presentationRelationDerivative (z : ι → ℂ) :
    (ι → ℂ) →L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.pi (fun j => polynomialEvaluationDerivative (P.relation j) z)

private theorem hasStrictFDerivAt_presentationRelationValues (z : ι → ℂ) :
    HasStrictFDerivAt (presentationRelationValues P) (presentationRelationDerivative P z) z :=
  hasStrictFDerivAt_pi.mpr (fun j =>
    hasStrictFDerivAt_polynomialEvaluation (P.relation j) z)

private theorem presentationRelationDerivative_dependent_bijective :
    Function.Bijective
      ((presentationRelationDerivative P (presentationPoint P e)).comp
        (dependentVariables P.map)) := by
  classical
  let z := presentationPoint P e
  let incl := dependentVariables P.map
  let g : (σ → ℂ) → (ι → ℂ) := fun v => z + incl v
  have h : HasStrictFDerivAt g incl 0 := by
    change HasStrictFDerivAt ((fun _ : σ → ℂ => z) + (incl : (σ → ℂ) → (ι → ℂ))) incl 0
    simpa only [zero_add] using
      (hasStrictFDerivAt_const (𝕜 := ℂ) z (0 : σ → ℂ)).add
        (incl.hasStrictFDerivAt (x := (0 : σ → ℂ)))
  have hR : HasStrictFDerivAt (presentationRelationValues P)
      (presentationRelationDerivative P z) (g 0) := by
    change HasStrictFDerivAt _ _ (z + incl 0)
    rw [map_zero, add_zero]
    exact hasStrictFDerivAt_presentationRelationValues P z
  have hcomp : HasStrictFDerivAt (dependentRelationValues P e)
      ((presentationRelationDerivative P z).comp incl) 0 := hR.comp 0 h
  rw [← hcomp.hasFDerivAt.fderiv]
  exact fderiv_dependentRelationValues_bijective P e

/-- Center the free generator coordinates at the given complex point and
use the defining relations as the other ambient coordinates. -/
def presentationCoordinates (z : ι → ℂ) : (FreeCoordinate P.map → ℂ) × (σ → ℂ) :=
  (restrictFree P.map (z - presentationPoint P e), presentationRelationValues P z)

omit [Fintype ι] in
@[simp] theorem presentationCoordinates_at_point :
    presentationCoordinates P e (presentationPoint P e) = 0 := by
  simp [presentationCoordinates, presentationRelationValues_at_point]

private def presentationCoordinatesDerivative :
    (ι → ℂ) →L[ℂ] ((FreeCoordinate P.map → ℂ) × (σ → ℂ)) :=
  (restrictFree P.map).prod (presentationRelationDerivative P (presentationPoint P e))

private theorem presentationCoordinatesDerivative_bijective :
    Function.Bijective (presentationCoordinatesDerivative P e) := by
  let i := P.map
  let R := presentationRelationDerivative P (presentationPoint P e)
  let D := presentationCoordinatesDerivative P e
  have hdep := presentationRelationDerivative_dependent_bijective P e
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).2
    intro v hv
    have hfree : restrictFree i v = 0 := congrArg Prod.fst hv
    have hrel : R v = 0 := congrArg Prod.snd hv
    have hd := eq_dependentVariables_of_restrictFree_eq_zero P.map_inj hfree
    have hz : (R.comp (dependentVariables i)) (v ∘ i) = 0 := by
      change R (dependentVariables i (v ∘ i)) = 0
      exact (congrArg R hd).symm.trans hrel
    have hvdep : v ∘ i = 0 := hdep.1 (hz.trans (map_zero _).symm)
    rw [hd, hvdep, map_zero]
  refine ⟨hinj, ?_⟩
  rintro ⟨w, r⟩
  let u := liftFree i w
  obtain ⟨a, ha⟩ := hdep.2 (r - R u)
  refine ⟨u + dependentVariables i a, Prod.ext ?_ ?_⟩
  · change restrictFree i (u + dependentVariables i a) = w
    rw [map_add, restrictFree_dependentVariables, add_zero, restrictFree_liftFree]
  · change R (u + dependentVariables i a) = r
    change R (dependentVariables i a) = r - R u at ha
    rw [map_add, ha, add_sub_cancel]

private def presentationCoordinatesDerivativeEquiv :
    (ι → ℂ) ≃L[ℂ] ((FreeCoordinate P.map → ℂ) × (σ → ℂ)) :=
  ContinuousLinearEquiv.ofBijective (presentationCoordinatesDerivative P e)
    (LinearMap.ker_eq_bot.mpr (presentationCoordinatesDerivative_bijective P e).1)
    (LinearMap.range_eq_top.mpr (presentationCoordinatesDerivative_bijective P e).2)

private theorem hasStrictFDerivAt_presentationCoordinates :
    HasStrictFDerivAt (presentationCoordinates P e)
      (presentationCoordinatesDerivativeEquiv P e : _ →L[ℂ] _)
      (presentationPoint P e) := by
  rw [presentationCoordinatesDerivativeEquiv, ContinuousLinearEquiv.coe_ofBijective]
  unfold presentationCoordinatesDerivative presentationCoordinates
  have hfree : HasStrictFDerivAt (fun z : ι → ℂ =>
      restrictFree P.map (z - presentationPoint P e)) (restrictFree P.map)
      (presentationPoint P e) := by
    let r := restrictFree P.map
    let z₀ := presentationPoint P e
    have hr : HasStrictFDerivAt
        ((r : (ι → ℂ) → (FreeCoordinate P.map → ℂ)) - fun _ => r z₀) r z₀ := by
      simpa only [sub_zero] using (r.hasStrictFDerivAt (x := z₀)).sub
        (hasStrictFDerivAt_const (𝕜 := ℂ) (r z₀) z₀)
    have heq : (fun z => r (z - z₀)) = (r : (ι → ℂ) → (FreeCoordinate P.map → ℂ)) -
        (fun _ => r z₀) := funext (fun z => map_sub r z z₀)
    change HasStrictFDerivAt (fun z => r (z - z₀)) r z₀
    rw [heq]
    exact hr
  exact hfree.prodMk (hasStrictFDerivAt_presentationRelationValues P (presentationPoint P e))

/-- The free generator coordinates and the defining relations form an open
local coordinate system near the complex point. -/
def presentationLocalCoordinates :
    OpenPartialHomeomorph (ι → ℂ) ((FreeCoordinate P.map → ℂ) × (σ → ℂ)) :=
  (hasStrictFDerivAt_presentationCoordinates P e).toOpenPartialHomeomorph
    (presentationCoordinates P e)

theorem presentationPoint_mem_localCoordinates_source :
    presentationPoint P e ∈ (presentationLocalCoordinates P e).source :=
  (hasStrictFDerivAt_presentationCoordinates P e).mem_toOpenPartialHomeomorph_source

theorem zero_mem_localCoordinates_target :
    0 ∈ (presentationLocalCoordinates P e).target := by
  unfold presentationLocalCoordinates
  simpa only [presentationCoordinates_at_point] using
    (hasStrictFDerivAt_presentationCoordinates P e).image_mem_toOpenPartialHomeomorph_target

theorem presentationLocalCoordinates_apply (z : ι → ℂ) :
    presentationLocalCoordinates P e z = presentationCoordinates P e z :=
  rfl

/-- The inverse chart parameterizes the local zero locus of the relations on
the slice where the relation coordinates vanish. -/
def presentationZeroLocusParam (w : FreeCoordinate P.map → ℂ) : ι → ℂ :=
  (presentationLocalCoordinates P e).symm (w, 0)

theorem presentationZeroLocusParam_correct {w : FreeCoordinate P.map → ℂ}
    (hw : (w, 0) ∈ (presentationLocalCoordinates P e).target) :
    presentationZeroLocusParam P e w ∈ (presentationLocalCoordinates P e).source ∧
    presentationCoordinates P e (presentationZeroLocusParam P e w) = (w, 0) := by
  constructor
  · exact (presentationLocalCoordinates P e).map_target hw
  · rw [← presentationLocalCoordinates_apply]
    exact (presentationLocalCoordinates P e).right_inv hw

theorem presentationZeroLocusParam_unique {z : ι → ℂ}
    (hz : z ∈ (presentationLocalCoordinates P e).source)
    (hR : presentationRelationValues P z = 0) :
    presentationZeroLocusParam P e (presentationCoordinates P e z).1 = z := by
  have h : ((presentationCoordinates P e z).1, (0 : σ → ℂ)) =
      presentationCoordinates P e z := Prod.ext rfl hR.symm
  unfold presentationZeroLocusParam
  rw [h, ← presentationLocalCoordinates_apply]
  exact (presentationLocalCoordinates P e).left_inv hz

theorem presentationZeroLocusParam_strictlyDifferentiable :
    ∃ D : (FreeCoordinate P.map → ℂ) →L[ℂ] (ι → ℂ),
      HasStrictFDerivAt (presentationZeroLocusParam P e) D 0 := by
  let push : (FreeCoordinate P.map → ℂ) →L[ℂ] ((FreeCoordinate P.map → ℂ) × (σ → ℂ)) :=
    (ContinuousLinearMap.id ℂ _).prod 0
  let e' := presentationCoordinatesDerivativeEquiv P e
  let hf := hasStrictFDerivAt_presentationCoordinates P e
  have h_inv : HasStrictFDerivAt (presentationLocalCoordinates P e).symm
      (e'.symm : _ →L[ℂ] _) 0 := by
    simpa only [HasStrictFDerivAt.localInverse_def, presentationLocalCoordinates,
      presentationCoordinates_at_point] using (hf.to_localInverse)
  have h_inv' : HasStrictFDerivAt (presentationLocalCoordinates P e).symm
      (e'.symm : _ →L[ℂ] _) (push 0) := by
    rw [map_zero]
    exact h_inv
  refine ⟨(e'.symm : _ →L[ℂ] _).comp push, ?_⟩
  change HasStrictFDerivAt (fun w => (presentationLocalCoordinates P e).symm (push w))
    ((e'.symm : _ →L[ℂ] _).comp push) 0
  exact h_inv'.comp 0 (push.hasStrictFDerivAt (x := 0))

theorem analyticAt_presentationCoordinates (z : ι → ℂ) :
    AnalyticAt ℂ (presentationCoordinates P e) z := by
  have hfree : AnalyticAt ℂ (fun v : ι → ℂ =>
      restrictFree P.map (v - presentationPoint P e)) z := by
    simp only [map_sub]
    exact ((restrictFree P.map).analyticAt z).sub analyticAt_const
  have hR : AnalyticAt ℂ (presentationRelationValues P) z := by
    apply AnalyticAt.pi
    intro j
    exact AnalyticAt.aeval_mvPolynomial
      (fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).analyticAt z)
      (P.relation j)
  exact hfree.prod hR

theorem analyticAt_presentationLocalCoordinates_symm :
    AnalyticAt ℂ (presentationLocalCoordinates P e).symm 0 := by
  let z := presentationPoint P e
  let c := presentationLocalCoordinates P e
  have hD : fderiv ℂ c z = (presentationCoordinatesDerivativeEquiv P e : _ →L[ℂ] _) :=
    (hasStrictFDerivAt_presentationCoordinates P e).hasFDerivAt.fderiv
  have h := c.analyticAt_symm' (presentationPoint_mem_localCoordinates_source P e)
    (analyticAt_presentationCoordinates P e z) hD
  change AnalyticAt ℂ (presentationLocalCoordinates P e).symm
    (presentationCoordinates P e (presentationPoint P e)) at h
  rw [presentationCoordinates_at_point] at h
  exact h

theorem analyticAt_presentationZeroLocusParam :
    AnalyticAt ℂ (presentationZeroLocusParam P e) 0 := by
  let push : (FreeCoordinate P.map → ℂ) →L[ℂ] ((FreeCoordinate P.map → ℂ) × (σ → ℂ)) :=
    (ContinuousLinearMap.id ℂ _).prod 0
  have h : AnalyticAt ℂ (presentationLocalCoordinates P e).symm (push 0) := by
    rw [map_zero]
    exact analyticAt_presentationLocalCoordinates_symm P e
  change AnalyticAt ℂ (fun w => (presentationLocalCoordinates P e).symm (push w)) 0
  exact h.comp (push.analyticAt 0)

#print axioms analyticAt_presentationCoordinates
#print axioms analyticAt_presentationLocalCoordinates_symm
#print axioms analyticAt_presentationZeroLocusParam
#print axioms presentationRelationValues_at_point
#print axioms presentationCoordinates_at_point
#print axioms presentationPoint_mem_localCoordinates_source
#print axioms zero_mem_localCoordinates_target
#print axioms presentationLocalCoordinates_apply
#print axioms presentationZeroLocusParam_correct
#print axioms presentationZeroLocusParam_unique
#print axioms presentationZeroLocusParam_strictlyDifferentiable

end CodexAIGC.AffineAnalyticPoints
