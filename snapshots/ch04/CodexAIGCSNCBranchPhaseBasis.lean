import CodexAIGCSNCBranchOrderBasis
import CodexAIGCDivisorialPhaseSections
import CodexAIGCSNCComplementPreimage
import CodexAIGCPuncturedPolydiskPhaseCharacters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 440000
open scoped BigOperators

namespace CodexAIGC.SNCBranchPhaseBasis

open CategoryTheory TopologicalSpace
  MixedHodge.PetersSteenbrink.Ch04 SNCPuncturedPolydiskCharts
  DivisorialPhaseSections SNCBranchOrderBasis

local notation "𝕋" => AddCircle (1 : ℝ)

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  {x : X.space} (c : AdaptedChart D.component x)

private def point {W : Opens X.space} (y : over D W) : W :=
  ⟨D.inclusion y.val, y.property⟩

private theorem branch_value {W : Opens X.space}
    (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (y : over D W) (i : ↥(activeCoordinates D c)) :
    (DivisorialCoordinateOrders.branch c W hW (branchIndex D c i)).val.val (point D y) =
      c.chart.val y.val.val i.val := by
  let j := Fin.castLE c.branches_le (branchIndex D c i)
  have hj : j = i.val := cast_branchIndex D c i
  let f : Coordinates X → ℂ := fun z => z j
  have hf : AnalyticOnNhd ℂ f (chartDomain X W c.chart) :=
    fun z _ => (ContinuousLinearMap.proj j : Coordinates X →L[ℂ] ℂ).analyticAt z
  have h : (DivisorialCoordinateOrders.branch c W hW (branchIndex D c i)).val.val (point D y) =
      c.chart.val y.val.val j :=
    HolomorphicCoordinateFunctions.fromCoordinates_at c.chart W hW f hf (point D y)
  exact h.trans (congrArg (c.chart.val y.val.val) hj)

theorem active_nonzero {W : Opens X.space}
    (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (y : over D W) (i : ↥(activeCoordinates D c)) :
    c.chart.val y.val.val i.val ≠ 0 := by
  intro hz
  let m := DivisorialCoordinateOrders.branch c W hW (branchIndex D c i)
  exact m.property (point D y) y.val.property ((branch_value D c hW y i).trans hz)

def coordinatePhase {W : Opens X.space}
    (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (y : over D W) (i : ↥(activeCoordinates D c)) : 𝕋 :=
  ComplexContinuousPhase.phase (c.chart.val y.val.val i.val) (active_nonzero D c hW y i)

private theorem phase_eq {z q : ℂ} (hz : z ≠ 0) (hq : q ≠ 0) (h : z = q) :
    ComplexContinuousPhase.phase z hz = ComplexContinuousPhase.phase q hq := by
  subst q
  rfl

private theorem phase_section_at (W : Opens X.space) (m : divisorialSubmonoid D W) (y : over D W) :
    phaseSection D W m y =
      ComplexContinuousPhase.phase (m.val.val (point D y)) (m.property (point D y) y.val.property) := rfl

private theorem phase_of_branch {W : Opens X.space}
    (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (y : over D W) (i : ↥(activeCoordinates D c)) :
    phaseSection D W (DivisorialCoordinateOrders.branch c W hW (branchIndex D c i)) y =
      coordinatePhase D c hW y i := by
  rw [phase_section_at, coordinatePhase]
  exact phase_eq _ _ (branch_value D c hW y i)

/-- A combination of actual branch generators evaluates to the corresponding
integer combination of their coordinate phases. -/
theorem evaluate_phase (W : Opens X.space) (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (n : ↥(activeCoordinates D c) → ℤ) (y : over D W) :
    completedPhase D W (groupClass D c W hW n) y =
      ∑ i : ↥(activeCoordinates D c), n i • coordinatePhase D c hW y i := by
  let ev : C(over D W, 𝕋) →ₗ[ℤ] 𝕋 :=
    { toFun := fun f => f y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (completedPhase D W (groupClass D c W hW n)) = _
  rw [groupClass, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, completedPhase_of]
  exact congrArg (fun v : 𝕋 => n i • v) (phase_of_branch D c hW y i)

/-- The coordinate sum at a point described by a punctured-polydisk chart. -/
theorem phase_at {W : Opens X.space} (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (n : ↥(activeCoordinates D c) → ℤ) (y : over D W) (r : ℝ)
    (z : ↥(PuncturedPolydiskProduct.domain (activeCoordinates D c) (c.chart.val x) r))
    (hz : c.chart.val y.val.val = z.val) :
    completedPhase D W (groupClass D c W hW n) y =
      ∑ i : ↥(activeCoordinates D c), n i • ComplexContinuousPhase.phase (z.val i.val)
        (PuncturedPolydiskPhaseCharacters.coordinate_ne_zero (activeCoordinates D c)
          (c.chart.val x) r z i) := by
  rw [evaluate_phase]
  apply Finset.sum_congr rfl
  intro i _
  unfold coordinatePhase
  have hi : c.chart.val y.val.val i.val = z.val i.val :=
    congrArg (fun a : Coordinates X => a i.val) hz
  exact congrArg (fun a : 𝕋 => n i • a) (phase_eq _ _ hi)

private def restrictPreimage {V W : Opens X.space} (h : V ≤ W) : C(over D V, over D W) :=
  ⟨fun y => ⟨y.val,h y.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- An integer combination of the actual branch generators cannot admit a
real lift near the chart center unless all its coefficients vanish. -/
theorem zero_of_local_lift {V W : Opens X.space}
    (hW : (W : Set X.space) ⊆ c.chart.val.source) (hVW : V ≤ W) (hxV : x ∈ V)
    (n : ↥(activeCoordinates D c) → ℤ) (g : C(over D V, ℝ))
    (hg : ∀ y : over D V, (g y : 𝕋) =
      completedPhase D W (groupClass D c W hW n) ((restrictPreimage D hVW) y)) :
    n = 0 := by
  obtain ⟨U,r,hUV,hxU,hr,e,he⟩ := SNCPuncturedPolydiskCharts.neighborhoods D V hxV c
  let K := activeCoordinates D c
  let B := ↥(PuncturedPolydiskProduct.domain K (c.chart.val x) r)
  let E : (over D U) ≃ₜ B := (SNCComplementPreimage.preimageHomeomorph D U).trans e
  have hc (i : Fin X.dimension) (hi : i ∈ K) : c.chart.val x i = 0 :=
    (Finset.mem_filter.1 hi).2.2
  let f : C(B, ℝ) := (g.comp (restrictPreimage D hUV)).comp ⟨E.symm, E.symm.continuous⟩
  have hf (z : B) : (f z : 𝕋) = ∑ i : ↥K, n i • ComplexContinuousPhase.phase (z.val i.val)
      (PuncturedPolydiskPhaseCharacters.coordinate_ne_zero K (c.chart.val x) r z i) := by
    let u : over D U := E.symm z
    let v : over D V := restrictPreimage D hUV u
    let w : over D W := restrictPreimage D hVW v
    have he₁ : (E u).val = c.chart.val w.val.val :=
      he (SNCComplementPreimage.preimageHomeomorph D U u)
    have he₂ : (E u).val = z.val := congrArg Subtype.val (E.apply_symm_apply z)
    change (g v : 𝕋) = _
    have hgv : (g v : 𝕋) = completedPhase D W (groupClass D c W hW n) w := hg v
    exact hgv.trans (phase_at D c hW n w r z (he₁.symm.trans he₂))
  exact PuncturedPolydiskPhaseCharacters.zero_of_real_lift K (c.chart.val x) r hr hc n f hf

#print axioms phase_at
#print axioms zero_of_local_lift

end CodexAIGC.SNCBranchPhaseBasis
