import CodexAIGCOrdinaryToLogMono
import CodexAIGCHolomorphicChartForms
import CodexAIGCHolomorphicFormGluing
import CodexAIGCChartDomainFromOpen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.HolomorphicDenseExtension

open MixedHodge.PetersSteenbrink.Ch04 ChartDomainFromOpen

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (W : Opens X.space) (p : ℕ)

private abbrev clean := W ⊓ D.openComplement

set_option maxHeartbeats 570000 in
private theorem exists_local (a : HolomorphicForm X (clean D W) p)
    (y : X.space) (hy : y ∈ W) (e : Chart X) (he : y ∈ e.val.source)
    (B : Coordinates X → Alt X p) (hB : AnalyticAt ℂ B (e.val y))
    (hEq : ∀ᶠ z in 𝓝 (e.val y), z ∈ chartDomain X (clean D W) e → B z = a.val e z) :
    ∃ U : Opens X.space, y ∈ U ∧ U ≤ W ∧ ∃ b : HolomorphicForm X U p,
      ∀ f z, z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) f → b.val f z = a.val f z := by
  have ht := (e.val.continuousAt he).tendsto
  have hnear : ∀ᶠ t in 𝓝 y, t ∈ W ∧ t ∈ e.val.source ∧ AnalyticAt ℂ B (e.val t) ∧
      (e.val t ∈ chartDomain X (clean D W) e → B (e.val t) = a.val e (e.val t)) := by
    filter_upwards [W.isOpen.mem_nhds hy, e.val.open_source.mem_nhds he,
      ht.eventually hB.eventually_analyticAt, ht.eventually hEq] with t hW hE hA h
    exact ⟨hW, hE, hA, h⟩
  obtain ⟨S, hS, hOpen, hyS⟩ := eventually_nhds_iff.mp hnear
  let U : Opens X.space := ⟨S, hOpen⟩
  have hUW : U ≤ W := fun t ht => (hS t ht).1
  have hUE : (U : Set X.space) ⊆ e.val.source := fun t ht => (hS t ht).2.1
  have hBU : AnalyticOnNhd ℂ B (chartDomain X U e) := by
    intro z hz
    have h := (hS _ (interior_subset hz.2)).2.2.1
    rwa [e.val.right_inv hz.1] at h
  let b := HolomorphicChartForms.form e U hUE B hBU
  refine ⟨U, hyS, hUW, b, ?_⟩
  intro f z hz
  let t := f.val.symm z
  have ht : t ∈ (U ⊓ D.openComplement : Opens X.space) := interior_subset hz.2
  have hf : t ∈ f.val.source := f.val.map_target hz.1
  have htz : f.val t = z := f.val.right_inv hz.1
  have hEt : t ∈ e.val.source := hUE ht.1
  have htW : t ∈ clean D W := ⟨hUW ht.1, ht.2⟩
  have hzc := coordinate_mem e (clean D W) ⟨t, htW⟩ hEt
  have hze := coordinate_mem e U ⟨t, ht.1⟩ hEt
  have ha : b.val e (e.val t) = a.val e (e.val t) :=
    (HolomorphicChartForms.form_at e U hUE B hBU _ hze).trans ((hS t ht.1).2.2.2 hzc)
  rw [← htz]
  apply ContinuousAlternatingMap.ext
  intro v
  have hb := b.property.1.2 f e t (by simpa only [U.isOpen.interior_eq] using ht.1) hf hEt v
  have hti : t ∈ interior ((clean D W : Opens X.space) : Set X.space) := by
    rw [(clean D W).isOpen.interior_eq]
    exact htW
  have hs := a.property.1.2 f e t hti hf hEt v
  rw [ha] at hb
  exact hb.trans hs.symm

set_option maxHeartbeats 680000 in
/-- Holomorphic extension germs of a form over the SNC complement glue to
a holomorphic form on the full open set. -/
theorem exists_of_chart_germs (a : HolomorphicForm X (clean D W) p)
    (h : ∀ (y : X.space), y ∈ W →
      ∃ e : Chart X, y ∈ e.val.source ∧ ∃ B : Coordinates X → Alt X p,
        AnalyticAt ℂ B (e.val y) ∧
        ∀ᶠ z in 𝓝 (e.val y), z ∈ chartDomain X (clean D W) e → B z = a.val e z) :
    ∃ b : HolomorphicForm X W p,
      formRestrict X (show ((clean D W : Opens X.space) : Set X.space) ⊆ W from inf_le_left) p b = a := by
  classical
  have hlocal (y : W) : ∃ U : Opens X.space, y.val ∈ U ∧ U ≤ W ∧
      ∃ b : HolomorphicForm X U p,
        ∀ f z, z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) f → b.val f z = a.val f z := by
    obtain ⟨e, he, B, hB, hEq⟩ := h y.val y.property
    exact exists_local D W p a y.val y.property e he B hB hEq
  choose U hU hUW b hb using hlocal
  have hcover : iSup U = W := by
    apply le_antisymm (iSup_le hUW)
    intro y hy
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hU ⟨y, hy⟩⟩
  have hcompatible : TopCat.Presheaf.IsCompatible (holomorphicFormPresheaf X p) U b := by
    intro i j
    let V := U i ⊓ U j
    change formRestrict X (show (V : Set X.space) ⊆ U i from inf_le_left) p (b i) =
      formRestrict X (show (V : Set X.space) ⊆ U j from inf_le_right) p (b j)
    apply OrdinaryToLogMono.sections_injective D V p
    apply Subtype.ext
    apply Subtype.ext
    funext f z
    let C := V ⊓ D.openComplement
    change (if z ∈ chartDomain X C f then (if z ∈ chartDomain X V f then (b i).val f z else 0) else 0) =
      (if z ∈ chartDomain X C f then (if z ∈ chartDomain X V f then (b j).val f z else 0) else 0)
    by_cases hz : z ∈ chartDomain X C f
    · have hzV : z ∈ chartDomain X V f := ⟨hz.1, interior_mono (inf_le_left : C ≤ V) hz.2⟩
      have hzi : z ∈ chartDomain X (U i ⊓ D.openComplement : Opens X.space) f :=
        ⟨hz.1, interior_mono (inf_le_inf_right _ (inf_le_left : V ≤ U i)) hz.2⟩
      have hzj : z ∈ chartDomain X (U j ⊓ D.openComplement : Opens X.space) f :=
        ⟨hz.1, interior_mono (inf_le_inf_right _ (inf_le_right : V ≤ U j)) hz.2⟩
      simp only [if_pos hz, if_pos hzV]
      exact (hb i f z hzi).trans (hb j f z hzj).symm
    · simp only [if_neg hz]
  let A := HolomorphicFormGluing.form U b hcompatible
  refine ⟨formRestrict X hcover.ge p A, ?_⟩
  apply Subtype.ext
  funext f z
  let C := clean D W
  change (if z ∈ chartDomain X C f then (if z ∈ chartDomain X W f then A.val f z else 0) else 0) = a.val f z
  by_cases hz : z ∈ chartDomain X C f
  · have hzW : z ∈ chartDomain X W f := ⟨hz.1, interior_mono (inf_le_left : C ≤ W) hz.2⟩
    let y := f.val.symm z
    have hy : y ∈ C := interior_subset hz.2
    let i : W := ⟨y, hy.1⟩
    have hzi : z ∈ chartDomain X (U i) f := by
      refine ⟨hz.1, ?_⟩
      rw [(U i).isOpen.interior_eq]
      exact hU i
    have hzic : z ∈ chartDomain X (U i ⊓ D.openComplement : Opens X.space) f := by
      refine ⟨hz.1, ?_⟩
      rw [(U i ⊓ D.openComplement).isOpen.interior_eq]
      exact ⟨hU i, hy.2⟩
    simp only [if_pos hz, if_pos hzW]
    exact (HolomorphicFormGluing.raw_eq U b hcompatible i f z hzi).trans (hb i f z hzic)
  · rw [if_neg hz]
    exact (a.property.1.1 f z hz).symm

#print axioms exists_of_chart_germs

end CodexAIGC.HolomorphicDenseExtension
