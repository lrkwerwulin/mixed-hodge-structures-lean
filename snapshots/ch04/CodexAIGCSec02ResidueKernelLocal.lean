import CodexAIGCSec02ResidueTopFaceCoefficient
import CodexAIGCSec02ResidueLowerWeightRestriction
import CodexAIGCSec02PointwiseResidueRestriction
import CodexAIGCLogarithmicLocalTopDecomposition
import CodexAIGCLogarithmicExpressionSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open scoped BigOperators

namespace CodexAIGC.Sec02ResidueKernelLocal

open MixedHodge.PetersSteenbrink.Ch04 SimplePoleFixedChartProbe
open Sec02PointwiseResidueLaw Sec02ResiduePointValue Sec02ResidueTopFaceCoefficient
open LogarithmicTopWeightSplit CoordinatePoleIdentity

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

private def evaluate {Y : AnalyticManifold} (E : SimpleNormalCrossingDivisor Y)
    (V : Set Y.space) (p : ℕ) (e : Chart Y) (z : Coordinates Y) :
    LogarithmicForm E V p →ₗ[ℂ] Alt Y p where
  toFun a := a.val.val e z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cast_weight {p p' : ℕ} (hp : p = p') {V : Opens X.space} {m : ℤ}
    (a : LogarithmicForm D V p) (ha : LogWeightMembership D V p m a) :
    LogWeightMembership D V p' m (cast (congrArg (LogarithmicForm D V) hp) a) := by
  cases hp
  exact ha

private theorem cast_sub_restrict {p p' : ℕ} (hp : p = p') {V U : Opens X.space} (h : U ≤ V)
    (a : LogarithmicForm D V p) (b : LogarithmicForm D U p) :
    cast (congrArg (LogarithmicForm D U) hp) (logFormRestrict D h p a - b) =
      logFormRestrict D h p' (cast (congrArg (LogarithmicForm D V) hp) a) -
        cast (congrArg (LogarithmicForm D U) hp) b := by
  cases hp
  rfl

set_option maxHeartbeats 1600000 in
/-- The kernel condition for the original residues lowers the weight of
the given local expression by one. All restrictions are those of the
original logarithmic sections and strata. -/
theorem lower_expression_of_zero_residues {q m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (a : LogarithmicForm D V (q + (m + 1))) (e : LocalLogExpression c V (q + (m + 1)) (m + 1))
    (he : ∀ z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart,
      a.val.val c.chart z = e.evaluate z)
    (R : ∀ (I : Finset (Fin D.count)) (p : ℕ) (U : Opens X.space),
      LogarithmicForm D U (I.card + p) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I U) p)
    (hLaw : ∀ I p U, Law D I p U (R I p U))
    (hR : ∀ (I : Finset (Fin D.count)), I.card = m + 1 →
      ∀ hp : q + (m + 1) = I.card + q,
        R I q V (cast (congrArg (LogarithmicForm D V) hp) a) = 0) :
    ∃ U : Opens X.space, U ≤ V ∧ x ∈ U ∧
      ∃ e' : LocalLogExpression c U (q + (m + 1)) m,
        ∀ z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart,
          a.val.val c.chart z = e'.evaluate z := by
  obtain ⟨W, hWV, hxW, b, α, hα, hsplit⟩ :=
    LogarithmicLocalTopDecomposition.decompose c q m V hx e
  have hW : (W : Set X.space) ⊆ c.chart.val.source := fun _ hy => hV (hWV hy)
  let p := q + (m + 1)
  let b₀ := LogarithmicExpressionSections.sectionValue c hW b
  let top := logFormRestrict D hWV p a - b₀
  have hWcomp {z : Coordinates X} (hz : z ∈ chartDomain X W c.chart)
      (hn : ∀ j ∈ branches c, z j ≠ 0) :
      z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart := by
    have hne : localEquation c z ≠ 0 := by
      rw [← branches_product c z]
      exact Finset.prod_ne_zero_iff.mpr hn
    refine ⟨hz.1, ?_⟩
    change c.chart.val.symm z ∈ interior ((W ⊓ D.openComplement : Opens X.space) : Set X.space)
    rw [(W ⊓ D.openComplement).isOpen.interior_eq]
    exact ⟨interior_subset hz.2, (equation_ne_iff D c z hz.1).mp hne⟩
  have hform : ∀ z ∈ chartDomain X W c.chart, (∀ j ∈ branches c, z j ≠ 0) →
      top.val.val c.chart z = LogarithmicNormalExpansion.sum (normals c) α z := by
    intro z hz hn
    have hzW := hWcomp hz hn
    have hzV : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart :=
      ⟨hzW.1, interior_mono (inter_subset_inter_left _ hWV) hzW.2⟩
    have hr : (logFormRestrict D hWV p a).val.val c.chart z = a.val.val c.chart z := if_pos hzW
    change evaluate D W p c.chart z (logFormRestrict D hWV p a - b₀) =
      LogarithmicNormalExpansion.sum (normals c) α z
    rw [map_sub]
    change (logFormRestrict D hWV p a).val.val c.chart z - b₀.val.val c.chart z =
      LogarithmicNormalExpansion.sum (normals c) α z
    rw [hr, he z hzV, LogarithmicExpressionSections.evaluate c hW b z hzW, hsplit z hz hn] <;> abel
  have hb : LogWeightMembership D W p (m : ℤ) b₀ :=
    LogarithmicExpressionSections.section_has_weight c hW b
  have hraw (I : Finset (Fin D.count)) (hi : I.card = m + 1) (hp : p = I.card + q)
      (t : (intersectionModel D I).analytic.space) (ht : t ∈ cleanOpen D I W)
      (f : Chart (intersectionModel D I).analytic) (hf : t ∈ f.val.source) :
      raw (cast (congrArg (LogarithmicForm D W) hp) top) f (f.val t) = 0 := by
    let a₁ := cast (congrArg (LogarithmicForm D V) hp) a
    let b₁ := cast (congrArg (LogarithmicForm D W) hp) b₀
    have hRest := LinearMap.congr_fun (Sec02PointwiseResidueRestriction.restriction
      (D := D) (I := I) (q := q) hWV (R I q V) (R I q W) (hLaw I q V) (hLaw I q W)) a₁
    change (logFormRestrict (intersectionBoundary D I).divisor
      (Sec02PointwiseResidueRestriction.stratumRestriction D I hWV) q) (R I q V a₁) =
      R I q W (logFormRestrict D hWV (I.card + q) a₁) at hRest
    rw [hR I hi hp, map_zero] at hRest
    have hLow := Sec02ResidueLowerWeight.cleanSection_eq_zero_of_weight b₁
      (m := (m : ℤ)) (by rw [hi]; omega) (cast_weight hp b₀ hb)
    have hLowRaw : raw b₁ f (f.val t) = 0 :=
      congrArg (fun H => H.val f (f.val t)) hLow
    have hLowR := (raw_eq_residue (R I q W) (hLaw I q W) b₁ t ht f hf).symm.trans hLowRaw
    rw [raw_eq_residue (R I q W) (hLaw I q W) _ t ht f hf]
    change (R I q W (cast (congrArg (LogarithmicForm D W) hp)
      (logFormRestrict D hWV p a - b₀))).val.val f (f.val t) = 0
    rw [cast_sub_restrict hp hWV, map_sub, show R I q W (logFormRestrict D hWV (I.card + q) a₁) = 0 from hRest.symm,
      zero_sub]
    change evaluate (intersectionBoundary D I).divisor (stratumOpen D I W) q f (f.val t)
      (-(R I q W b₁)) = 0
    rw [map_neg]
    change - (R I q W b₁).val.val f (f.val t) = 0
    rw [hLowR, neg_zero]
  have hface := coefficients_vanish_near c W hxW top α hα hform hraw
  obtain ⟨U, hUW, hxU, e', he'⟩ :=
    Sec02ResidueFaceReassembly.decomposition_has_lower_expression c W hxW b α hα hface
  refine ⟨U, hUW.trans hWV, hxU, e', ?_⟩
  intro z hz
  have hzU : z ∈ chartDomain X U c.chart := ⟨hz.1, interior_mono inter_subset_left hz.2⟩
  have hzW : z ∈ chartDomain X W c.chart := ⟨hzU.1, interior_mono hUW hzU.2⟩
  have hzV : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart :=
    ⟨hz.1, interior_mono (inter_subset_inter_left _ (hUW.trans hWV)) hz.2⟩
  have hne : localEquation c z ≠ 0 := (equation_ne_iff D c z hz.1).mpr (interior_subset hz.2).2
  have hn : ∀ j ∈ branches c, z j ≠ 0 := Finset.prod_ne_zero_iff.mp (show product (branches c) z ≠ 0 by
    rwa [branches_product c z])
  have hn' (j : Fin c.branches) : z (Fin.castLE c.branches_le j) ≠ 0 :=
    hn _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
  exact ((he z hzV).trans (hsplit z hzW hn)).trans (he' z hzU hn').symm

#print axioms lower_expression_of_zero_residues

end CodexAIGC.Sec02ResidueKernelLocal
