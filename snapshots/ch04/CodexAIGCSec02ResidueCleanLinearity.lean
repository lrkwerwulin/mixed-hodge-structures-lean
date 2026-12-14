import CodexAIGCSec02ResidueCleanHolomorphic
import CodexAIGCSec02ResidueFixedNumerator
import CodexAIGCCoordinateProductDense

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueCleanLinearity

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw Sec02ResiduePointValue
open Sec02ResidueCoordinateContraction Sec02ResidueCleanHolomorphic
open SimplePoleFixedChartProbe ChartDomainFromOpen
attribute [local instance] Classical.propDecidable

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {V : Opens X.space} {q : ℕ}

private abbrev model := intersectionModel D I
private abbrev Y := (model (D := D) (I := I)).analytic

private theorem numerator_germ {a : LogarithmicForm D V (I.card + q)} {y : (Y (D := D) (I := I)).space}
    (b : LocalNumerator D I q V a y)
    (c : IntersectionAdaptedChart D I ((model (D := D) (I := I)).underlying y)) (hb : b.chart = c) :
    let e := c.adapted.chart
    let z₀ := e.val ((model (D := D) (I := I)).map y)
    AnalyticAt ℂ (b.numerator.val e) z₀ ∧ ∀ᶠ z in 𝓝 z₀, localEquation c.adapted z ≠ 0 →
      b.numerator.val e z = localEquation c.adapted z • a.val.val e z := by
  subst c
  let e := b.chart.adapted.chart
  let x := (model (D := D) (I := I)).map y
  let z₀ := e.val x
  change AnalyticAt ℂ (b.numerator.val e) z₀ ∧ ∀ᶠ z in 𝓝 z₀, localEquation b.chart.adapted z ≠ 0 →
    b.numerator.val e z = localEquation b.chart.adapted z • a.val.val e z
  have hx : x ∈ e.val.source := b.openSet_in_chart b.point_mem
  have hz₀ : z₀ ∈ chartDomain X b.openSet e := coordinate_mem e b.openSet ⟨x, b.point_mem⟩ hx
  refine ⟨b.numerator.property.2 e z₀ hz₀, ?_⟩
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ chartDomain X b.openSet e :=
    (e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz₀
  filter_upwards [hnear] with z hz hne
  have hzD : z ∈ chartDomain X (b.openSet ⊓ D.openComplement : Opens X.space) e := by
    refine ⟨hz.1, ?_⟩
    change e.val.symm z ∈ interior ((b.openSet ⊓ D.openComplement : Opens X.space) : Set X.space)
    rw [(b.openSet ⊓ D.openComplement).isOpen.interior_eq]
    exact ⟨interior_subset hz.2, (equation_ne_iff D b.chart.adapted z hz.1).mp hne⟩
  have heq : localEquation b.chart.adapted z =
      ∏ i : Fin I.card, z (Fin.castLE (b.chart.enough.trans b.chart.adapted.branches_le) i) := by
    unfold localEquation
    refine Fintype.prod_equiv (finCongr b.branch_count) _ _ (fun i => ?_)
    exact congrArg z (Fin.ext rfl)
  rw [heq]
  exact b.numerator_eq z hzD

private theorem value_as_contract {a : LogarithmicForm D V (I.card + q)}
    (y : (Y (D := D) (I := I)).space) (hy : (model (D := D) (I := I)).map y ∈ V)
    (hc : (model (D := D) (I := I)).underlying y ∈ cleanIntersectionSet D I)
    (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source)
    (c : IntersectionAdaptedChart D I ((model (D := D) (I := I)).underlying y))
    (b : LocalNumerator D I q V a y) (hb : b.chart = c) :
    value a y hy hc e =
      contract (q := q)
        (fun i : Fin I.card => Pi.single
          (Fin.castLE (c.enough.trans c.adapted.branches_le) i) 1)
        (fderiv ℂ (fun z => c.adapted.chart.val ((model (D := D) (I := I)).map
          (e.val.symm z))) (e.val y))
        (b.numerator.val c.adapted.chart (c.adapted.chart.val ((model (D := D) (I := I)).map y))) := by
  subst c
  apply ContinuousAlternatingMap.ext
  intro v
  rw [value_formula hy hc b e he, contract_apply] <;> rfl

set_option maxHeartbeats 650000 in
private theorem value_combination
    (s : ℂ) (a₁ a₂ : LogarithmicForm D V (I.card + q))
    (y : (Y (D := D) (I := I)).space) (hy : (model (D := D) (I := I)).map y ∈ V)
    (hc : (model (D := D) (I := I)).underlying y ∈ cleanIntersectionSet D I)
    (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source) :
    value (s • a₁ + a₂) y hy hc e = s • value a₁ y hy hc e + value a₂ y hy hc e := by
  obtain ⟨c, hbranches⟩ := exists_cleanAdaptedChart D I ((model (D := D) (I := I)).underlying y) hc
  obtain ⟨b₁,h₁⟩ := Sec02ResidueFixedNumerator.exists_at_chart a₁ y hy c hbranches
  obtain ⟨b₂,h₂⟩ := Sec02ResidueFixedNumerator.exists_at_chart a₂ y hy c hbranches
  obtain ⟨b,h⟩ := Sec02ResidueFixedNumerator.exists_at_chart (s • a₁ + a₂) y hy c hbranches
  let g := c.adapted.chart
  let z₀ := g.val ((model (D := D) (I := I)).map y)
  obtain ⟨hAn₁, hEq₁⟩ := numerator_germ b₁ c h₁
  obtain ⟨hAn₂, hEq₂⟩ := numerator_germ b₂ c h₂
  obtain ⟨hAn, hEq⟩ := numerator_germ b c h
  let J := Finset.univ.image (Fin.castLE c.adapted.branches_le)
  have hproduct (z : Coordinates X) : (∏ i ∈ J, z i) = localEquation c.adapted z := by
    simp only [J, localEquation]
    rw [Finset.prod_image]
    intro i _ j _ hij
    exact Fin.ext (show i.val = j.val from congrArg (fun a : Fin X.dimension => a.val) hij)
  have hsum : b.numerator.val g z₀ = s • b₁.numerator.val g z₀ + b₂.numerator.val g z₀ := by
    have hs : AnalyticAt ℂ (fun _ : Coordinates X => s) z₀ := analyticAt_const
    have hr : AnalyticAt ℂ (fun z => s • b₁.numerator.val g z + b₂.numerator.val g z) z₀ :=
      (hs.smul hAn₁).add hAn₂
    refine CoordinateProductDense.extend_equality J z₀ hAn.continuousAt hr.continuousAt ?_
    filter_upwards [hEq₁, hEq₂, hEq] with z hz₁ hz₂ hz hne
    have hnon : localEquation c.adapted z ≠ 0 := hproduct z ▸ hne
    rw [hz hnon, hz₁ hnon, hz₂ hnon]
    change localEquation c.adapted z •
      (s • a₁.val.val g z + a₂.val.val g z) =
        s • (localEquation c.adapted z • a₁.val.val g z) +
          localEquation c.adapted z • a₂.val.val g z
    rw [smul_add, smul_comm (localEquation c.adapted z) s]
  rw [value_as_contract y hy hc e he c b h, value_as_contract y hy hc e he c b₁ h₁,
    value_as_contract y hy hc e he c b₂ h₂, hsum, map_add, map_smul]

private theorem clean_combination (s : ℂ) (a₁ a₂ : LogarithmicForm D V (I.card + q)) :
    cleanSection (s • a₁ + a₂) = s • cleanSection a₁ + cleanSection a₂ := by
  apply Subtype.ext
  funext e z
  change raw (s • a₁ + a₂) e z = s • raw a₁ e z + raw a₂ e z
  by_cases hz : z ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e
  · let y := e.val.symm z
    have hy : y ∈ cleanOpen D I V := interior_subset hz.2
    simp only [raw, dif_pos hz]
    exact value_combination s a₁ a₂ y hy.1 (clean_of_boundary_complement D I y hy.2) e
      (e.val.map_target hz.1)
  · simp only [raw, dif_neg hz, add_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    change (0 : ℂ) = s * 0
    rw [mul_zero]

private theorem clean_zero :
    cleanSection (0 : LogarithmicForm D V (I.card + q)) = 0 := by
  have h := clean_combination (1 : ℂ) (0 : LogarithmicForm D V (I.card + q)) 0
  simp only [one_smul, add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The pointwise residue, regarded as a holomorphic section off the
remaining branches, is linear in the original logarithmic section. -/
def linear (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) (q : ℕ)
    (V : Opens X.space) :
    LogarithmicForm D V (I.card + q) →ₗ[ℂ] HolomorphicForm (Y (D := D) (I := I)) (cleanOpen D I V) q where
  toFun := cleanSection
  map_add' a b := by simpa only [one_smul] using clean_combination (1 : ℂ) a b
  map_smul' s a := by
    change cleanSection (s • a) = s • cleanSection a
    simpa only [add_zero, clean_zero] using clean_combination s a 0

#print axioms linear

end CodexAIGC.Sec02ResidueCleanLinearity
