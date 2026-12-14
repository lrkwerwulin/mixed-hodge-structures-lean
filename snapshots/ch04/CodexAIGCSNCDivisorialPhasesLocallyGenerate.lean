import CodexAIGCSNCBranchPhaseBasis
import CodexAIGCContinuousCircleQuotient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace CodexAIGC.SNCDivisorialPhasesLocallyGenerate

open CategoryTheory TopologicalSpace
  MixedHodge.PetersSteenbrink.Ch04 SNCPuncturedPolydiskCharts
  DivisorialPhaseSections SNCBranchOrderBasis

local notation "𝕋" => AddCircle (1 : ℝ)

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

def restrictPreimage {V W : Opens X.space} (h : W ≤ V) : C(over D W, over D V) :=
  ⟨fun y => ⟨y.val, h y.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- The phases of the original branch coordinates generate the local circle
sections modulo real lifts. -/
theorem locally_generate {V : Opens X.space}
    (s : C(over D V, 𝕋)) {x : X.space} (hx : x ∈ V) :
    ∃ (W : Opens X.space) (hWV : W ≤ V), x ∈ W ∧
      ∃ (a : DivisorialGroupRaw D W) (g : C(over D W, ℝ)),
        s.comp (restrictPreimage D hWV) =
          ContinuousCircleQuotient.quotient.toContinuousMap.comp g + completedPhase D W a := by
  obtain ⟨c⟩ := D.adapted x
  let O : Opens X.space := ⟨c.chart.val.source, c.chart.val.open_source⟩
  obtain ⟨W, r, hW, hxW, hr, e, he⟩ :=
    SNCPuncturedPolydiskCharts.neighborhoods D (V ⊓ O) ⟨hx, c.contains⟩ c
  have hWV : W ≤ V := hW.trans inf_le_left
  have hWO : (W : Set X.space) ⊆ c.chart.val.source := fun _ hy => (hW hy).2
  let K := activeCoordinates D c
  let A := PuncturedPolydiskProduct.domain K (c.chart.val x) r
  let b := SNCComplementPreimage.preimageHomeomorph D W
  let E : (over D W) ≃ₜ ↥A := b.trans e
  have hc (i : Fin X.dimension) (hi : i ∈ K) :
    c.chart.val x i = 0 := (Finset.mem_filter.1 hi).2.2
  let sW := s.comp (restrictPreimage D hWV)
  let t : C(↥A, 𝕋) := sW.comp ⟨E.symm, E.symm.continuous⟩
  obtain ⟨n, g, hg⟩ := PuncturedPolydiskPhaseCharacters.decompose K (c.chart.val x) r hr hc t
  refine ⟨W, hWV, hxW, groupClass D c W hWO n, g.comp ⟨E, E.continuous⟩, ?_⟩
  apply ContinuousMap.ext
  intro y
  have hs : t (E y) = sW y := by
    change sW (E.symm (E y)) = sW y
    exact congrArg (fun z => sW z) (E.symm_apply_apply y)
  have hy := (hs.symm.trans (hg (E y)))
  exact hy.trans (congrArg (fun v : 𝕋 => (g (E y) : 𝕋) + v)
    (SNCBranchPhaseBasis.phase_at D c hWO n y r (E y) (he (b y)).symm).symm)

#print axioms locally_generate

end CodexAIGC.SNCDivisorialPhasesLocallyGenerate
