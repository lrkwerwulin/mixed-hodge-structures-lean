import CodexAIGCHolomorphicCoordinateFunctions
import CodexAIGCAnalyticCoordinateProductDivision
import CodexAIGCAnalyticCoordinateQuotientGluing
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.CoordinateProductIdeal
open MixedHodge.PetersSteenbrink.Ch04 HolomorphicCoordinateFunctions CoordinatePoleIdentity

variable {X : AnalyticManifold} (e : Chart X) (V : Opens X.space)
  (he : (V : Set X.space) ⊆ e.val.source) (S : Finset (Fin X.dimension))

def equation : HolomorphicFunction X V :=
  fromCoordinates e V he (product S) (fun z _ => product_analytic S z)

theorem equation_at (x : V) : (equation e V he S).val x = product S (e.val x.val) :=
  fromCoordinates_at e V he (product S) _ x

theorem equation_restrict {W : Opens X.space} (hWV : W ≤ V) :
    functionRestrict X hWV (equation e V he S) =
      equation e W (fun _ hx => he (hWV hx)) S := by
  apply Subtype.ext
  funext x
  change (equation e V he S).val ⟨x.val, hWV x.property⟩ =
    (equation e W (fun _ hx => he (hWV hx)) S).val x
  rw [equation_at, equation_at]

theorem regular (g : HolomorphicFunction X V) (h : equation e V he S * g = 0) : g = 0 := by
  apply Subtype.ext
  funext x
  change g.val x = 0
  have hz := coordinate_mem e V x (he x.property)
  rw [← value_at e V g x (he x.property)]
  apply CoordinateProductDense.extend_equality S (e.val x.val)
    (value_analytic e V g _ hz).continuousAt continuousAt_const
  filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz]
    with z hz' hne
  let y : V := ⟨e.val.symm z, interior_subset hz'.2⟩
  have hmul := congrArg (fun f : HolomorphicFunction X V => f.val y) h
  change (equation e V he S).val y * g.val y = 0 at hmul
  rw [equation_at] at hmul
  change product S (e.val (e.val.symm z)) * g.val y = 0 at hmul
  rw [e.val.right_inv hz'.1] at hmul
  exact (value_from_coordinates e V g z hz').trans ((mul_eq_zero.mp hmul).resolve_left hne)

theorem divides_of_vanishing (g : HolomorphicFunction X V)
    (hg : ∀ x : V, product S (e.val x.val) = 0 → g.val x = 0) :
    equation e V he S ∣ g := by
  let U := chartDomain X V e
  have hU : IsOpen U := e.val.isOpen_inter_preimage_symm isOpen_interior
  have hl (z : Coordinates X) (hz : z ∈ U) :
      ∃ q : Coordinates X → ℂ, AnalyticAt ℂ q z ∧
        ∀ᶠ w in 𝓝 z, value e V g w = product S w * q w := by
    apply AnalyticCoordinateProductDivision.product S z (value_analytic e V g z hz)
    intro i hi
    filter_upwards [hU.mem_nhds hz] with w hw hzi
    let y : V := ⟨e.val.symm w, interior_subset hw.2⟩
    have hz0 : product S (e.val y.val) = 0 := by
      change product S (e.val (e.val.symm w)) = 0
      rw [e.val.right_inv hw.1]
      exact Finset.prod_eq_zero hi hzi
    exact (value_from_coordinates e V g w hw).trans (hg y hz0)
  obtain ⟨q, hq, heq⟩ := AnalyticCoordinateQuotientGluing.glue S U hU (value e V g) hl
  let b := fromCoordinates e V he q hq
  refine ⟨b, ?_⟩
  apply Subtype.ext
  funext x
  change g.val x = (equation e V he S).val x * b.val x
  rw [equation_at, fromCoordinates_at, ← value_at e V g x (he x.property)]
  exact heq _ (coordinate_mem e V x (he x.property))

theorem radical :
    (Ideal.span ({equation e V he S} : Set (HolomorphicFunction X V))).IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  intro g hg
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hg
  apply Ideal.mem_span_singleton.mpr
  apply divides_of_vanishing e V he S g
  intro x hx
  have h := congrArg (fun f : HolomorphicFunction X V => f.val x) hb
  change (g.val x)^2 = (equation e V he S).val x * b.val x at h
  rw [equation_at, hx, zero_mul, pow_two] at h
  exact (mul_eq_zero.mp h).elim id id

end CodexAIGC.CoordinateProductIdeal
