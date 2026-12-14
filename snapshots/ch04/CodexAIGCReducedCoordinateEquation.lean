import CodexAIGCAnalyticHyperplaneZeros
import CodexAIGCCoordinateProductIdeal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.ReducedCoordinateEquation

open MixedHodge.PetersSteenbrink.Ch04 HolomorphicCoordinateFunctions
open CoordinateProductIdeal CoordinatePoleIdentity

private theorem isUnit_of_reduced_square_factor {R : Type*} [CommRing R] {t l b : R}
    (ht : t = l * (l * b)) (hred : (Ideal.span ({t} : Set R)).IsRadical)
    (hreg : ∀ g : R, t * g = 0 → g = 0) : IsUnit l := by
  have hs : (l * b)^2 ∈ Ideal.span ({t} : Set R) := Ideal.mem_span_singleton.mpr
    ⟨b, by rw [ht]; ring⟩
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)] at hred
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (hred (l * b) hs)
  have hzero : t * (1 - l * g) = 0 := by
    have he : t = t * (l * g) := calc
      t = l * (l * b) := ht
      _ = l * (t * g) := congrArg (l * ·) hg
      _ = t * (l * g) := by ring
    rw [mul_sub, mul_one, ← he, sub_self]
  exact isUnit_iff_exists_inv.mpr ⟨g, (sub_eq_zero.mp (hreg _ hzero)).symm⟩

/-- A reduced equation of a union of coordinate hyperplanes differs
from their product by a factor nonzero at every point. -/
theorem nonvanishing_factor {X : AnalyticManifold} (e : Chart X) (V : Opens X.space)
    (he : (V : Set X.space) ⊆ e.val.source) (S : Finset (Fin X.dimension))
    (t : HolomorphicFunction X V)
    (hZ : ∀ x : V, t.val x = 0 ↔ product S (e.val x.val) = 0)
    (hred : ∀ (W : Opens X.space) (h : W ≤ V),
      (Ideal.span ({functionRestrict X h t} : Set (HolomorphicFunction X W))).IsRadical)
    (hreg : ∀ (W : Opens X.space) (h : W ≤ V) (g : HolomorphicFunction X W),
      functionRestrict X h t * g = 0 → g = 0) :
    ∃ q : HolomorphicFunction X V, t = equation e V he S * q ∧ ∀ x : V, q.val x ≠ 0 := by
  classical
  obtain ⟨q, hq⟩ := divides_of_vanishing e V he S t (fun x hx => (hZ x).2 hx)
  refine ⟨q, hq, ?_⟩
  intro x hqx
  let p := e.val x.val
  let F := value e V q
  have hp := coordinate_mem e V x (he x.property)
  have hF : AnalyticAt ℂ F p := value_analytic e V q p hp
  have hFp : F p = 0 := (value_at e V q x (he x.property)).trans hqx
  have hU : IsOpen (chartDomain X V e) := e.val.isOpen_inter_preimage_symm isOpen_interior
  have hFZ : ∀ᶠ z in 𝓝 p, F z = 0 → ∃ i ∈ S, z i = 0 := by
    filter_upwards [hU.mem_nhds hp] with z hz hfz
    let y : V := ⟨e.val.symm z, interior_subset hz.2⟩
    have hyq : q.val y = 0 := (value_from_coordinates e V q z hz).symm.trans hfz
    have hyt : t.val y = 0 := by
      have hf := congrArg (fun f : HolomorphicFunction X V => f.val y) hq
      change t.val y = (equation e V he S).val y * q.val y at hf
      rw [hyq, mul_zero] at hf
      exact hf
    have hprod := (hZ y).mp hyt
    change product S (e.val (e.val.symm z)) = 0 at hprod
    rw [e.val.right_inv hz.1] at hprod
    exact Finset.prod_eq_zero_iff.mp hprod
  have hFn : ¬ ∀ᶠ z in 𝓝 p, F z = 0 := by
    intro hz
    have hd := mem_closure_iff_frequently.mp (CoordinateProductDense.nonzero_product S p)
    obtain ⟨z, hne, hi⟩ := (hd.and_eventually (hz.mp hFZ)).exists
    exact hne (Finset.prod_eq_zero_iff.mpr hi)
  obtain ⟨i, hi, hpi, hFi⟩ :=
    ComplexAnalysis.exists_hyperplane_of_analytic_zeros S hF hFp hFn hFZ
  have hloc : ∀ᶠ y in 𝓝 x.val, e.val y i = 0 → F (e.val y) = 0 :=
    (e.val.continuousAt (he x.property)).tendsto.eventually hFi
  obtain ⟨U, hU', hUo, hxU⟩ := eventually_nhds_iff.mp hloc
  let W : Opens X.space := V ⊓ ⟨U, hUo⟩
  let hWV : W ≤ V := inf_le_left
  have heW : (W : Set X.space) ⊆ e.val.source := fun _ hy => he (hWV hy)
  let qW := functionRestrict X hWV q
  let L := equation e W heW {i}
  obtain ⟨b, hb⟩ : L ∣ qW := by
    apply divides_of_vanishing e W heW {i}
    intro y hy
    have hyi : e.val y.val i = 0 := by simpa only [product, Finset.prod_singleton] using hy
    exact (value_at e V q ⟨y.val, hWV y.property⟩ (heW y.property)).symm.trans
      (hU' _ y.property.2 hyi)
  let C := equation e W heW (S.erase i)
  have hprod : equation e W heW S = L * C := by
    apply Subtype.ext
    funext y
    change (equation e W heW S).val y = L.val y * C.val y
    simp only [L, C, equation_at, product, Finset.prod_singleton]
    exact (Finset.mul_prod_erase S _ hi).symm
  let tW := functionRestrict X hWV t
  have htW : tW = L * (L * (C * b)) := by
    dsimp only [tW]
    rw [hq, map_mul, equation_restrict e V he S hWV, hprod]
    change (L * C) * qW = _
    rw [hb]
    ring
  have hu := isUnit_of_reduced_square_factor htW (hred W hWV) (hreg W hWV)
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
  let xW : W := ⟨x.val, x.property, hxU⟩
  have heq := congrArg (fun f : HolomorphicFunction X W => f.val xW) hu
  change L.val xW * u.val xW = 1 at heq
  simp only [L, equation_at, product, Finset.prod_singleton, show e.val xW.val i = 0 from hpi,
    zero_mul, zero_ne_one] at heq

#print axioms nonvanishing_factor

end CodexAIGC.ReducedCoordinateEquation
