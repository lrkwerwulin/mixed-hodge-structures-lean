import CodexAIGCSec02ResidueCoordinateFaces
import CodexAIGCSec02ResidueNumeratorPermutation
import CodexAIGCSec02ResidueTopNumerator
import CodexAIGCSec02ResidueTupleOrder
import CodexAIGCSec02ResidueFaceReassembly

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.Sec02ResidueTopFaceCoefficient

open MixedHodge.PetersSteenbrink.Ch04 SimplePoleFixedChartProbe
open AlternatingCoordinateWedgeCoefficient AnalyticCoordinateFaceRestriction CoordinatePoleIdentity
open LogarithmicTopWeightSplit Sec02ResidueCoordinateFaces Sec02ResiduePointValue
open Sec02PointwiseResidueLaw

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

theorem branches_product (z : Coordinates X) :
    product (branches c) z = localEquation c z := by
  have hB : branches c = Finset.univ.image (Fin.castLE c.branches_le) := by
    ext j
    simp only [branches, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.isLt
  rw [hB, product, Finset.prod_image (fun _ _ _ _ h => Fin.castLE_injective _ h)] <;> rfl

private theorem analytic_cast {p p' : ℕ} (hp : p = p')
    (N : Coordinates X → Alt X p) {z : Coordinates X} (h : AnalyticAt ℂ N z) :
    AnalyticAt ℂ (fun w => cast (congrArg (Alt X) hp) (N w)) z := by
  cases hp
  exact h

private theorem numerator_eq_cast {p p' : ℕ} (hp : p = p') {V : Opens X.space}
    (a : LogarithmicForm D V p) (e : Chart X) (z : Coordinates X) (u : ℂ) (A : Alt X p)
    (h : A = u • a.val.val e z) :
    cast (congrArg (Alt X) hp) A =
      u • (cast (congrArg (LogarithmicForm D V) hp) a).val.val e z := by
  cases hp
  exact h

theorem raw_eq_residue {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
    (R : LogarithmicForm D V (I.card + q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q)
    (hR : Law D I q V R) (a : LogarithmicForm D V (I.card + q))
    (t : (intersectionModel D I).analytic.space) (ht : t ∈ cleanOpen D I V)
    (e : Chart (intersectionModel D I).analytic) (he : t ∈ e.val.source) :
    raw a e (e.val t) = (R a).val.val e (e.val t) := by
  have hc := clean_of_boundary_complement D I t ht.2
  obtain ⟨b⟩ := Sec02ResidueLocalNumerator.exists_localNumerator D I q V a t ht.1 hc
  rw [raw_value a ht e he]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [value_formula ht.1 hc b e he]
  exact (hR a t ht.1 hc b e he v).symm

set_option maxHeartbeats 1350000 in
/-- If the geometric residues are zero, the coefficient of each top
summand has zero tangential restriction at the clean points of its
coordinate face. The chart and intersection are the original ones. -/
theorem zero_at_clean_face {q m : ℕ} {V : Opens X.space}
    (a : LogarithmicForm D V (q + m))
    (α : ↥(faces c m) → Coordinates X → Alt X q)
    (hform : ∀ z ∈ chartDomain X V c.chart, (∀ j ∈ branches c, z j ≠ 0) →
      a.val.val c.chart z = LogarithmicNormalExpansion.sum (normals c) α z)
    (hraw : ∀ (I : Finset (Fin D.count)) (hi : I.card = m) (hp : q + m = I.card + q)
      (t : (intersectionModel D I).analytic.space), t ∈ cleanOpen D I V →
      ∀ e : Chart (intersectionModel D I).analytic, t ∈ e.val.source →
        raw (cast (congrArg (LogarithmicForm D V) hp) a) e (e.val t) = 0)
    (k : ↥(faces c m)) (z : Coordinates X) (hz : z ∈ chartDomain X V c.chart)
    (ha : ∀ j, AnalyticAt ℂ (α j) z)
    (hK : ∀ j ∈ k.val, z j = 0)
    (hrest : ∀ j ∈ branches c \ k.val, z j ≠ 0) :
    (α k z).compContinuousLinearMap (project k.val) = 0 := by
  let K := k.val
  let B := branches c
  let I := labels c K (face_subset c k)
  let y := c.chart.val.symm z
  let N := Sec02ResidueTopNumerator.numerator B (normals c) α
  have hsupport (j : ↥(faces c m)) : coordinateSet (normals c j) ⊆ B := by
    rw [coordinateSet_normals]
    exact face_subset c j
  have hy := c.chart.val.map_target hz.1
  have hyV : y ∈ V := interior_subset hz.2
  have hyz : c.chart.val y = z := c.chart.val.right_inv hz.1
  have hpattern (j : Fin c.branches) :
      c.chart.val y (Fin.castLE c.branches_le j) = 0 ↔ Fin.castLE c.branches_le j ∈ K := by
    rw [hyz]
    constructor
    · intro h
      by_contra hn
      have hj : Fin.castLE c.branches_le j ∈ B := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      exact hrest _ (Finset.mem_sdiff.mpr ⟨hj, hn⟩) h
    · exact hK _
  obtain ⟨t, hty, htclean⟩ := exists_clean_stratum_point c (face_subset c k) hy hpattern
  let M := intersectionModel D I
  have ht : t ∈ cleanOpen D I V :=
    ⟨show M.map t ∈ V from hty.symm ▸ hyV, htclean⟩
  have htSrc : M.map t ∈ c.chart.val.source := hty.symm ▸ hy
  have hzt : c.chart.val (M.map t) = z := (congrArg c.chart.val hty).trans hyz
  have hi : I.card = m := (card_labels c K (face_subset c k)).trans ((Finset.mem_filter.mp k.property).2)
  have hp : q + m = I.card + q := by rw [hi, Nat.add_comm]
  let a' := cast (congrArg (LogarithmicForm D V) hp) a
  let N' (w : Coordinates X) := cast (congrArg (Alt X) hp) (N w)
  have hNa : AnalyticAt ℂ N' (c.chart.val (M.map t)) := by
    rw [hzt]
    exact analytic_cast hp N (Sec02ResidueTopNumerator.analytic_numerator B (normals c) α ha)
  have hN' : ∀ᶠ w in 𝓝 (c.chart.val (M.map t)), localEquation c w ≠ 0 →
      N' w = localEquation c w • a'.val.val c.chart w := by
    rw [hzt]
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ chartDomain X V c.chart :=
      (c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz
    filter_upwards [hnear] with w hw hne
    have ho : ∀ j ∈ B, w j ≠ 0 := Finset.prod_ne_zero_iff.mp (show product B w ≠ 0 by
      rw [branches_product c w]
      exact hne)
    apply numerator_eq_cast hp a c.chart w _ _
    rw [show N w = _ from Sec02ResidueTopNumerator.numerator_eq_on_complement B (normals c)
      (normals_injective c) hsupport α w ho, branches_product c w, hform w hw ho]
  obtain ⟨h, s, hs⟩ := exists_ordered_permutation c I (M.underlying t) htSrc
  let normalIndex (j : Fin I.card) := Fin.castLE c.branches_le (s (Fin.castLE h j))
  have hindex : coordinateSet normalIndex = K := ordered_support c (face_subset c k) h s hs
  have hInjective : Function.Injective normalIndex :=
    (Fin.castLE_injective c.branches_le).comp (s.injective.comp (Fin.castLE_injective h))
  have hincl : Finset.univ.image normalIndex ⊆ Finset.univ.image (normals c k) := by
    change coordinateSet normalIndex ⊆ coordinateSet (normals c k)
    rw [hindex, coordinateSet_normals]
  obtain ⟨s₀, hs₀⟩ := Sec02ResidueTupleOrder.exists_perm_of_support hi (normals c k) normalIndex hInjective hincl
  have hmem (i : Fin I.card) : normalIndex i ∈ K := by
    rw [← hindex]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmem' (i : Fin m) : normals c k i ∈ K := by
    have hcoords : coordinateSet (normals c k) = K := coordinateSet_normals c k
    rw [← hcoords]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  apply ContinuousAlternatingMap.ext
  intro v
  let v' (i : Fin q) := project K (v i)
  have hzero (i : Fin q) {j : Fin X.dimension} (hj : j ∈ K) : v' i j = 0 := by
    change project K (v i) j = 0
    rw [project_apply, if_pos hj]
  have he := Sec02ResidueNumeratorPermutation.numerator_eval_eq_zero c s a' t ht htSrc h hs
    hNa hN' (hraw I hi hp t ht) v' (fun i j => hzero i (hmem j))
  rw [hzt] at he
  have he' := (Sec02ResidueTupleOrder.eval_eq_zero_iff_of_card hi hp (N z) v'
    (fun j => (Pi.single (normals c k j) 1 : Coordinates X))
    (fun j => (Pi.single (normalIndex j) 1 : Coordinates X)) s₀
    (fun j => by rw [hs₀ j] <;> rfl)).mpr he
  rw [← Sec02ResidueTupleOrder.extend_eq_append v' m (normals c k)] at he'
  have hzeroCoords : ∀ j ∈ coordinateSet (normals c k), z j = 0 := by
    rw [coordinateSet_normals]
    exact hK
  change Sec02ResidueTopNumerator.numerator B (normals c) α z
    (LogarithmicNormalTuple.extendTuple v' m (normals c k)) = 0 at he'
  rw [Sec02ResidueTopNumerator.numerator_evaluate_on_face B (normals c)
    (normals_injective c) hsupport (normals_distinct c) α k z hzeroCoords v'
    (fun i j => hzero i (hmem' j))] at he'
  have hprod : product (B \ coordinateSet (normals c k)) z ≠ 0 := by
    rw [coordinateSet_normals]
    exact Finset.prod_ne_zero_iff.mpr hrest
  change α k z v' = 0
  exact (mul_eq_zero.mp he').resolve_left hprod

set_option maxHeartbeats 1050000 in
/-- Extend the vanishing of the top coefficients from the clean points
to their coordinate faces in the chart decomposition. -/
theorem coefficients_vanish_near {q m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (a : LogarithmicForm D V (q + (m + 1)))
    (α : ↥(faces c (m + 1)) → Coordinates X → Alt X q)
    (ha : ∀ j, AnalyticAt ℂ (α j) (c.chart.val x))
    (hform : ∀ z ∈ chartDomain X V c.chart, (∀ j ∈ branches c, z j ≠ 0) →
      a.val.val c.chart z = LogarithmicNormalExpansion.sum (normals c) α z)
    (hraw : ∀ (I : Finset (Fin D.count)) (hi : I.card = m + 1) (hp : q + (m + 1) = I.card + q)
      (t : (intersectionModel D I).analytic.space), t ∈ cleanOpen D I V →
      ∀ e : Chart (intersectionModel D I).analytic, t ∈ e.val.source →
        raw (cast (congrArg (LogarithmicForm D V) hp) a) e (e.val t) = 0) :
    ∀ k : ↥(faces c (m + 1)), ∀ᶠ z in 𝓝 (c.chart.val x),
      (∀ j ∈ k.val, z j = 0) → (α k z).compContinuousLinearMap (project k.val) = 0 := by
  let z₀ := c.chart.val x
  have hdom : z₀ ∈ chartDomain X V c.chart := HolomorphicChartRealization.value_mem c.chart hx c.contains
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ chartDomain X V c.chart :=
    (c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hdom
  have hA : ∀ᶠ z in 𝓝 z₀, ∀ j, AnalyticAt ℂ (α j) z :=
    Filter.eventually_all.mpr (fun j => (ha j).eventually_analyticAt)
  intro k
  let F (z : Coordinates X) := (α k z).compContinuousLinearMap (project k.val)
  let L : Alt X q →L[ℂ] Alt X q := ContinuousAlternatingMap.compContinuousLinearMapCLM (project k.val)
  apply Sec02ResidueFaceReassembly.vanish_on_face_of_clean (branches c) k.val F
  · exact hA.mono (fun z hz => (((L.analyticAt _).comp (hz k)).continuousAt : ContinuousAt F z))
  · filter_upwards [hnear, hA] with z hz hα hzero hrest
    exact zero_at_clean_face c a α hform hraw k z hz hα hzero hrest

#print axioms zero_at_clean_face
#print axioms raw_eq_residue
#print axioms coefficients_vanish_near

end CodexAIGC.Sec02ResidueTopFaceCoefficient
