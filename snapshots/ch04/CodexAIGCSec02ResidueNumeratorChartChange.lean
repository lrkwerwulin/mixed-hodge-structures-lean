import CodexAIGCSec02PointwiseResidueLaw
import CodexAIGCHolomorphicLocalScalarProduct
import CodexAIGCStacksLogLocalGenerationProbe

/-! Transformation of the actual holomorphic numerators under an ordered
change of the divisor coordinates. The equality extends to the stratum
by density of the locus on which all defining coordinates are nonzero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.Sec02ResidueNumeratorChartChange

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw
open StacksLogLocalGenerationProbe

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
variable {a : LogarithmicForm D V (I.card+q)} {y : (intersectionModel D I).analytic.space}

private abbrev c (b : LocalNumerator D I q V a y) := b.chart.adapted.chart

private abbrev normal (b : LocalNumerator D I q V a y) (i : Fin I.card) : Fin X.dimension :=
  Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i

private theorem point_domain (U : Opens X.space) (e : Chart X) (x : X.space)
    (hU : x ∈ U) (he : x ∈ e.val.source) : e.val x ∈ chartDomain X U e := by
  refine ⟨e.val.map_source he, ?_⟩
  change e.val.symm (e.val x) ∈ interior (U : Set X.space)
  rw [e.val.left_inv he, U.isOpen.interior_eq]
  exact hU

set_option maxHeartbeats 650000 in
theorem transform (b b' : LocalNumerator D I q V a y)
    (r : Fin I.card → Coordinates X → ℂ)
    (hr : ∀ i, AnalyticAt ℂ (r i) ((c b).val ((intersectionModel D I).map y)))
    (hE : ∀ᶠ z in 𝓝 ((c b).val ((intersectionModel D I).map y)), ∀ i,
      (c b').val ((c b).val.symm z) (normal b' i) = z (normal b i) * r i z) :
    let x := (intersectionModel D I).map y
    let z₀ := (c b).val x
    let L := fderiv ℂ (fun z => (c b').val ((c b).val.symm z)) z₀
    ∀ v : Fin (I.card+q) → Coordinates X,
      b'.numerator.val (c b') ((c b').val x) (fun i => L (v i)) =
        (∏ i, r i z₀) * b.numerator.val (c b) z₀ v := by
  let x := (intersectionModel D I).map y
  let e := c b
  let f := c b'
  let z₀ := e.val x
  let L := fderiv ℂ (fun z => f.val (e.val.symm z)) z₀
  let scalar (z : Coordinates X) := ∏ i, r i z
  let W := b.openSet ⊓ b'.openSet
  have he : x ∈ e.val.source := b.openSet_in_chart b.point_mem
  have hf : x ∈ f.val.source := b'.openSet_in_chart b'.point_mem
  have hb := b.numerator.property.2 e z₀ (point_domain b.openSet e x b.point_mem he)
  have hb' := b'.numerator.property.2 e z₀ (point_domain b'.openSet e x b'.point_mem he)
  have hscalar : AnalyticAt ℂ scalar z₀ :=
    Finset.univ.analyticAt_fun_prod (fun i _ => hr i)
  have hN : b'.numerator.val e z₀ = scalar z₀ • b.numerator.val e z₀ := by
    refine CoordinateProductDense.extend_equality (branches b.chart.adapted) z₀
      hb'.continuousAt (hscalar.smul hb).continuousAt ?_
    filter_upwards [SimplePoleFixedChartProbe.nonzero_domain D W x
      (show x ∈ W from ⟨b.point_mem,b'.point_mem⟩) b.chart.adapted, hE] with z hz hu hn
    have hNZ : localEquation b.chart.adapted z ≠ 0 :=
      fun h => hn ((product_branches (D := D) b.chart.adapted z).trans h)
    have hzD := hz hNZ
    let t := e.val.symm z
    have hte : t ∈ e.val.source := e.val.map_target hzD.1
    have htz : e.val t = z := e.val.right_inv hzD.1
    have htW : t ∈ (W : Set X.space) ∩ D.openComplement := interior_subset hzD.2
    have htO : t ∈ b.openSet := htW.1.1
    have htO' : t ∈ b'.openSet := htW.1.2
    have htf : t ∈ f.val.source := b'.openSet_in_chart htO'
    have htU' : t ∈ interior (b'.openSet : Set X.space) := by
      rw [b'.openSet.isOpen.interior_eq]
      exact htO'
    have htlog : t ∈ interior ((V : Set X.space) ∩ D.openComplement) := by
      rw [interior_inter,V.isOpen.interior_eq,D.openComplement.isOpen.interior_eq]
      exact ⟨b.openSet_le htO,htW.2⟩
    have h₁ := b.numerator_eq (e.val t) (point_domain
      (b.openSet ⊓ D.openComplement) e t ⟨htO,htW.2⟩ hte)
    have h₂ := b'.numerator_eq (f.val t) (point_domain
      (b'.openSet ⊓ D.openComplement) f t ⟨htO',htW.2⟩ htf)
    have h₂' := HolomorphicLocalScalarProduct.scalar_eq_in_chart
      b'.numerator a.val f e t htU' htlog htf hte _ h₂
    change b.numerator.val e (e.val t) = _ at h₁
    change b'.numerator.val e (e.val t) = _ at h₂'
    rw [htz] at h₁ h₂'
    have hprod : (∏ i, f.val t (normal b' i)) =
        scalar z * (∏ i, z (normal b i)) := by
      calc
        _ = ∏ i, z (normal b i) * r i z := by
          apply Finset.prod_congr rfl
          intro i _
          exact hu i
        _ = _ := by
          rw [Finset.prod_mul_distrib]
          exact mul_comm _ _
    change b'.numerator.val e z = scalar z • b.numerator.val e z
    rw [h₂', h₁, hprod, smul_smul]
  change ∀ v : Fin (I.card+q) → Coordinates X,
    b'.numerator.val f (f.val x) (fun i => L (v i)) = scalar z₀ * b.numerator.val e z₀ v
  intro v
  have hxU' : x ∈ interior (b'.openSet : Set X.space) := by
    rw [b'.openSet.isOpen.interior_eq]
    exact b'.point_mem
  have h := b'.numerator.property.1.2 e f x hxU' he hf v
  change b'.numerator.val e z₀ v = b'.numerator.val f (f.val x) (fun i => L (v i)) at h
  change b'.numerator.val f (f.val x) (fun i => L (v i)) = scalar z₀ * _
  rw [← h, hN, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

#print axioms transform

end CodexAIGC.Sec02ResidueNumeratorChartChange
