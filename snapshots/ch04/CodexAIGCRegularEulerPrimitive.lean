import CodexAIGCAnalyticCoordinateDivision
import CodexAIGCAnalyticCoordinatePrimitive
import CodexAIGCComplexSegmentPrimitive
import CodexAIGCPuncturedDiscEulerSplit
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.RegularEulerPrimitive

open CoordinateDivisionCoefficients PuncturedDiscEulerSplit ParametricEulerDerivative

variable {d : ℕ}

private def splitLinear (i : Fin (d+1)) : E (d+1) ≃ₗ[ℂ] E d × ℂ where
  toEquiv := (Fin.insertNthEquiv (fun _ : Fin (d+1) => ℂ) i).symm.trans (Equiv.prodComm ℂ (E d))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Splitting the distinguished variable off from the remaining coordinates
uses the original tuple and preserves its complex linear structure. -/
def split (i : Fin (d+1)) : E (d+1) ≃L[ℂ] E d × ℂ :=
  (splitLinear i).toContinuousLinearEquiv

@[simp]
theorem split_apply (i : Fin (d+1)) (z : E (d+1)) :
    split i z = (fun j => z (i.succAbove j), z i) := rfl

@[simp]
theorem split_symm_apply (i : Fin (d+1)) (z : E d × ℂ) :
    (split i).symm z = Fin.insertNth i z.2 z.1 := rfl

/-- Subtracting the value on the coordinate face gives a holomorphic
multiple of the selected variable. -/
theorem exists_quotient (i : Fin (d+1)) {f : E d × ℂ → ℂ} {p : E d}
    (hf : AnalyticAt ℂ f (p,0)) :
    ∃ g : E d × ℂ → ℂ, AnalyticAt ℂ g (p,0) ∧
      ∀ᶠ z in 𝓝 (p,0), f z - f (z.1,0) = z.2 * g z := by
  let e := split i
  let x := e.symm (p,0)
  let G (a : E d × ℂ) := f a - f (a.1,0)
  have hpr : AnalyticAt ℂ (fun a : E d × ℂ => (a.1, (0 : ℂ))) (p,0) :=
    analyticAt_fst.prod analyticAt_const
  have hG : AnalyticAt ℂ G (p,0) := hf.sub (hf.comp (f := fun a : E d × ℂ => (a.1,0)) hpr)
  have hx : e x = (p,0) := e.apply_symm_apply _
  have hxi : x i = 0 := congrArg Prod.snd hx
  have hGi : AnalyticAt ℂ (G ∘ e) x :=
    hG.comp_of_eq (e.toContinuousLinearMap.analyticAt x) hx
  have hv : ∀ᶠ z in 𝓝 x, z i = 0 → (G ∘ e) z = 0 := by
    apply Eventually.of_forall
    intro z hz
    change f (e z) - f ((e z).1,0) = 0
    have he : e z = ((e z).1,0) := Prod.ext rfl hz
    exact sub_eq_zero.mpr (congrArg f he)
  obtain ⟨q,hq,heq⟩ := AnalyticCoordinateDivision.on_coordinate_hyperplane i x hxi hGi hv
  refine ⟨q ∘ e.symm, hq.comp (e.symm.toContinuousLinearMap.analyticAt (p,0)), ?_⟩
  have ht : Tendsto (fun z : E d × ℂ => e.symm z) (𝓝 (p,0)) (𝓝 x) :=
    e.symm.continuous.continuousAt.tendsto
  filter_upwards [ht.eventually heq] with z hz
  change G (e (e.symm z)) = (e.symm z) i * q (e.symm z) at hz
  have hzi : (e.symm z) i = z.2 := congrArg Prod.snd (e.apply_symm_apply z)
  rw [e.apply_symm_apply, hzi] at hz
  exact hz

/-- The regular Euler primitive itself is holomorphic at the coordinate face. -/
theorem exists_primitive (i : Fin (d+1)) {f : E d × ℂ → ℂ} {p : E d}
    (hf : AnalyticAt ℂ f (p,0)) :
    ∃ g : E d × ℂ → ℂ, AnalyticAt ℂ g (p,0) ∧
      ∀ᶠ z in 𝓝 (p,0), euler g z = f z - f (z.1,0) := by
  obtain ⟨q,hq,hfac⟩ := exists_quotient i hf
  let g := AnalyticCoordinatePrimitive.primitive q 0
  have hga : AnalyticAt ℂ g (p,0) := AnalyticCoordinatePrimitive.analyticAt_base hq
  refine ⟨g,hga,?_⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hq.eventually_analyticAt
  filter_upwards [ball_mem_nhds (p,0) hr, hga.eventually_analyticAt, hfac] with z hz hg hzfac
  have hz' : max (dist z.1 p) (dist z.2 (0 : ℂ)) < r := by
    simpa only [mem_ball, Prod.dist_eq] using hz
  have hp : dist z.1 p < r := (max_lt_iff.mp hz').1
  have hw : z.2 ∈ ball (0 : ℂ) r := (max_lt_iff.mp hz').2
  have hqD : DifferentiableOn ℂ (fun w => q (z.1,w)) (ball (0 : ℂ) r) := by
    intro w hw
    have hw' : (z.1,w) ∈ ball (p,0) r := by
      simpa only [mem_ball, Prod.dist_eq] using (max_lt hp hw)
    have han : AnalyticAt ℂ q (z.1,w) := hball hw'
    have hs : AnalyticAt ℂ (fun v : ℂ => (z.1,v)) w := analyticAt_const.prod analyticAt_id
    exact (han.comp (f := fun v : ℂ => (z.1,v)) hs).differentiableAt.differentiableWithinAt
  have hD := ComplexSegmentPrimitive.hasDerivAt_on_ball hr hw hqD
  have hD' : HasDerivAt (fun w : ℂ => g (z.1,w)) (q (z.1,z.2)) z.2 := hD
  have h1 := (hasDerivAt_vertical (p := z.1) (z := z.2) hg.differentiableAt).unique hD'
  change z.2 * AnalyticDirectionalDerivative.applyAt g (0,1) (z.1,z.2) = _
  rw [h1]
  exact hzfac.symm

#print axioms split
#print axioms exists_quotient
#print axioms exists_primitive

end CodexAIGC.RegularEulerPrimitive
