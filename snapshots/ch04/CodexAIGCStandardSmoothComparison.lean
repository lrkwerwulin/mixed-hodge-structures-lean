import CodexAIGCStandardSmoothChartHomeomorph

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open Filter Topology AlgebraicGeometry
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (r : chartRing c)
variable {ι σ : Type} [Fintype ι] [Fintype σ]
variable (P : Algebra.SubmersivePresentation ℂ (Localization.Away r) ι σ)
variable (x : c.domain) (hx : c.evaluation x r ≠ 0) (t : Chart X.analytic)

/-- The coordinate comparison from the given analytic chart to the free
generator coordinates of the standard-smooth presentation. -/
def standardSmoothCoordinateComparison (z : Coordinates X.analytic) :
    FreeCoordinate P.map → ℂ :=
  fun k => principalRegularInCoordinates c r t (P.val k.val) z -
    principalChartEvaluation c r x hx (P.val k.val)

theorem analyticAt_standardSmoothCoordinateComparison (ht : x.val ∈ t.val.source) :
    AnalyticAt ℂ (standardSmoothCoordinateComparison c r P x hx t) (t.val x.val) :=
  analyticAt_standardSmoothFreeCoordinates c r t P x hx ht

private theorem principalRegularInCoordinates_eq
    (z : Coordinates X.analytic) (y : PrincipalChartDomain c r)
    (hy : y.val.val = t.val.symm z) (b : Localization.Away r) :
    principalRegularInCoordinates c r t b z = principalEvaluationEquiv c r y b := by
  have hd : t.val.symm z ∈ c.domain := hy ▸ y.val.property
  let y' : c.domain := ⟨t.val.symm z, hd⟩
  have hyy : y' = y.val := Subtype.ext hy.symm
  have hne : c.evaluation y' r ≠ 0 := hyy.symm ▸ y.property
  have hqq : (⟨y', hne⟩ : PrincipalChartDomain c r) = y := Subtype.ext hyy
  rw [principalRegularInCoordinates, dif_pos hd, dif_pos hne]
  change principalEvaluationEquiv c r ⟨y', hne⟩ b = _
  rw [hqq]

/-- The free-coordinate map reads back the parameter on the part of
the range expressed in the original analytic coordinates. -/
theorem standardSmoothCoordinateComparison_readback
    (w : presentationParameterDomain P (principalChartEvaluation c r x hx))
    (z : Coordinates X.analytic)
    (hw : standardSmoothChartFamily c r P x hx w = t.val.symm z) :
    standardSmoothCoordinateComparison c r P x hx t z = w.val := by
  let E := standardSmoothChartHomeomorph c r P x hx
  let y := E w
  have hpt : y.val.val.val = t.val.symm z :=
    (standardSmoothChartHomeomorph_apply c r P x hx w).trans hw
  have hread : standardSmoothRead c r P x hx y = w := E.symm_apply_apply w
  funext k
  change principalRegularInCoordinates c r t (P.val k.val) z -
    principalChartEvaluation c r x hx (P.val k.val) = w.val k
  rw [principalRegularInCoordinates_eq c r t z y.val hpt]
  exact (standardSmoothRead_apply c r P x hx y k).symm.trans
    (congrArg (fun u => u.val k) hread)

/-- In the originally given analytic coordinates the free generators
give a locally injective holomorphic map at the chosen complex point. -/
theorem standardSmoothCoordinateComparison_at_base (ht : x.val ∈ t.val.source) :
    standardSmoothCoordinateComparison c r P x hx t (t.val x.val) = 0 := by
  let w₀ : presentationParameterDomain P (principalChartEvaluation c r x hx) :=
    ⟨0, zero_mem_presentationParameterDomain P (principalChartEvaluation c r x hx)⟩
  have h : standardSmoothChartFamily c r P x hx w₀ = t.val.symm (t.val x.val) :=
    (standardSmoothChartFamily_at_zero c r P x hx).trans (t.val.left_inv ht).symm
  exact standardSmoothCoordinateComparison_readback c r P x hx t w₀ _ h

theorem locally_injOn_standardSmoothCoordinateComparison (ht : x.val ∈ t.val.source) :
    ∃ U : Set (Coordinates X.analytic), U ∈ 𝓝 (t.val x.val) ∧
      Set.InjOn (standardSmoothCoordinateComparison c r P x hx t) U := by
  let V := Set.range (standardSmoothChartFamily c r P x hx)
  let U := t.val.target ∩ t.val.symm ⁻¹' V
  have hV : IsOpen V := isOpen_range_standardSmoothChartFamily c r P x hx
  have hU : IsOpen U := t.val.isOpen_inter_preimage_symm hV
  have h₀ : t.val x.val ∈ U := by
    refine ⟨t.val.map_source ht, ?_⟩
    change t.val.symm (t.val x.val) ∈ V
    rw [t.val.left_inv ht]
    exact basePoint_mem_range_standardSmoothChartFamily c r P x hx
  refine ⟨U, hU.mem_nhds h₀, ?_⟩
  intro a ha b hb hab
  obtain ⟨u, hu⟩ := ha.2
  obtain ⟨v, hv⟩ := hb.2
  have hEq : u = v := Subtype.ext
    ((standardSmoothCoordinateComparison_readback c r P x hx t u a hu).symm.trans
      (hab.trans (standardSmoothCoordinateComparison_readback c r P x hx t v b hv)))
  have hp : t.val.symm a = t.val.symm b := hu.symm.trans (hEq ▸ hv)
  exact (t.val.right_inv ha.1).symm.trans ((congrArg t.val hp).trans (t.val.right_inv hb.1))

/-- The coordinate comparison sends the neighborhood filter of the
original point onto the neighborhood filter of zero in the free coordinates. -/
theorem map_nhds_standardSmoothCoordinateComparison (ht : x.val ∈ t.val.source) :
    Filter.map (standardSmoothCoordinateComparison c r P x hx t) (𝓝 (t.val x.val)) = 𝓝 0 := by
  let D := presentationParameterDomain P (principalChartEvaluation c r x hx)
  let w₀ : D := ⟨0, zero_mem_presentationParameterDomain P (principalChartEvaluation c r x hx)⟩
  let f := standardSmoothChartFamily c r P x hx
  let C := standardSmoothCoordinateComparison c r P x hx t
  have h₀ : f w₀ = x.val := standardSmoothChartFamily_at_zero c r P x hx
  have hfcont : Continuous f := continuous_standardSmoothChartFamily c r P x hx
  have hfm : Filter.map f (𝓝 w₀) = 𝓝 x.val := by
    rw [← h₀]
    exact (isOpenEmbedding_standardSmoothChartFamily c r P x hx).isOpenMap.map_nhds_eq
      hfcont.continuousAt
  have htm : Filter.map t.val (𝓝 x.val) = 𝓝 (t.val x.val) := t.val.map_nhds_eq ht
  have hmem : ∀ᶠ w in 𝓝 w₀, f w ∈ t.val.source := by
    have h : ∀ᶠ y in 𝓝 (f w₀), y ∈ t.val.source := by
      rw [h₀]
      exact t.val.open_source.mem_nhds ht
    exact hfcont.continuousAt.tendsto.eventually h
  have hread : (C ∘ t.val ∘ f) =ᶠ[𝓝 w₀] (Subtype.val : D → (FreeCoordinate P.map → ℂ)) := by
    filter_upwards [hmem] with w hw
    exact standardSmoothCoordinateComparison_readback c r P x hx t w (t.val (f w))
      (t.val.left_inv hw).symm
  have hD : IsOpen D := isOpen_presentationParameterDomain P _
  calc
    Filter.map C (𝓝 (t.val x.val)) =
        Filter.map C (Filter.map t.val (Filter.map f (𝓝 w₀))) := by rw [hfm, htm]
    _ = Filter.map (C ∘ t.val ∘ f) (𝓝 w₀) := by
      rw [Filter.map_map, Filter.map_map]
      rfl
    _ = Filter.map (Subtype.val : D → (FreeCoordinate P.map → ℂ)) (𝓝 w₀) := Filter.map_congr hread
    _ = 𝓝 0 := hD.isOpenEmbedding_subtypeVal.isOpenMap.map_nhds_eq continuous_subtype_val.continuousAt

#print axioms standardSmoothCoordinateComparison_at_base
#print axioms map_nhds_standardSmoothCoordinateComparison
#print axioms analyticAt_standardSmoothCoordinateComparison
#print axioms standardSmoothCoordinateComparison_readback
#print axioms locally_injOn_standardSmoothCoordinateComparison

end CodexAIGC.AffineAnalyticPoints
