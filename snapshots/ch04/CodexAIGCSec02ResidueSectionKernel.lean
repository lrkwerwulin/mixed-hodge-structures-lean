import CodexAIGCSec02ResidueFoundation
import CodexAIGCSec02ResidueKernelLocal
import CodexAIGCSec02ResidueEmptyIntersection
import CodexAIGCSec02ResidueWeightDegree

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace

namespace CodexAIGC.Sec02ResidueSectionKernel

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueRestriction

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem eq_zero_of_cast_zero {V : Opens X.space} {p p' : ℕ} (h : p = p')
    (a : LogarithmicForm D V p) (ha : cast (congrArg (LogarithmicForm D V) h) a = 0) : a = 0 := by
  cases h
  exact ha

private theorem cast_restrict {V W : Opens X.space} (hWV : W ≤ V) {p p' : ℕ} (hp : p = p')
    (a : LogarithmicForm D V p) :
    cast (congrArg (LogarithmicForm D W) hp) (logFormRestrict D hWV p a) =
      logFormRestrict D hWV p' (cast (congrArg (LogarithmicForm D V) hp) a) := by
  cases hp
  rfl

private theorem evaluate_cast_domain {x : X.space} (c : AdaptedChart D.component x)
    {U V : Set X.space} (h : U = V) {p m : ℕ} (e : LocalLogExpression c U p m) (z : Coordinates X) :
    (cast (congrArg (fun W => LocalLogExpression c W p m) h) e).evaluate z = e.evaluate z := by
  cases h
  rfl

set_option maxHeartbeats 1600000 in
/-- On the original logarithmic presheaf, the kernel of all residues of
cardinality m consists of sections in the preceding weight. -/
theorem lower_of_zero_residues (V : Opens X.space) (p m : ℕ)
    (a : logWeightSubmodule D V p (m : ℤ))
    (hres : ∀ (I : Finset (Fin D.count)), I.card = m →
      ∀ (q : ℕ) (hp : p = I.card + q),
        residueSections D I q V (cast (congrArg (LogarithmicForm D V) hp) a.val) = 0) :
    LogWeightMembership D V p ((m : ℤ) - 1) a.val := by
  cases m with
  | zero =>
    rw [LogWeightMembership, if_pos (by omega)]
    let I : Finset (Fin D.count) := ∅
    have hI : I.card = 0 := Finset.card_empty
    have hp : p = I.card + p := by rw [hI, Nat.zero_add]
    apply eq_zero_of_cast_zero D hp a.val
    exact Sec02ResidueEmptyIntersection.eq_zero_of_zero_residue D p V
      (residueSections D I p V) (residueSections_local_formula D I p V) _ (hres I hI p hp)
  | succ m =>
    have hindex : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [show ((m.succ : ℕ) : ℤ) - 1 = (m : ℤ) from hindex,
      LogWeightMembership, if_neg (by omega), Int.toNat_natCast]
    intro x hx
    have ha : LogWeightMembership D V p ((m + 1 : ℕ) : ℤ) a.val := a.property
    rw [LogWeightMembership, if_neg (by omega), Int.toNat_natCast] at ha
    obtain ⟨c, O, hxO, hO, e, he⟩ := ha x hx
    by_cases hpm : p ≤ m
    · obtain ⟨f, hf⟩ := Sec02ResidueWeightDegree.bounded_expression e
      have hm : min p (m + 1) ≤ m := (min_le_left _ _).trans hpm
      obtain ⟨g, hg⟩ := LogarithmicExpressionSum.increase hm f
      exact ⟨c, O, hxO, hO, g, fun z hz => (he z hz).trans ((hg z).trans (hf z)).symm⟩
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ p by omega)
      have hp : p = q + (m + 1) := by omega
      subst hp
      let W := V ⊓ O
      let hWV : W ≤ V := inf_le_left
      let aW := logFormRestrict D hWV (q + (m + 1)) a.val
      have hxW : x ∈ W := ⟨hx, hxO⟩
      have hWsrc : (W : Set X.space) ⊆ c.chart.val.source := fun _ hz => hO hz.2
      have heW : ∀ z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart,
          aW.val.val c.chart z = e.evaluate z := by
        intro z hz
        have hz' : aW.val.val c.chart z = a.val.val.val c.chart z := if_pos hz
        exact hz'.trans (he z hz)
      have hRW (I : Finset (Fin D.count)) (hI : I.card = m + 1) (h : q + (m + 1) = I.card + q) :
          residueSections D I q W (cast (congrArg (LogarithmicForm D W) h) aW) = 0 := by
        change residueSections D I q W (cast (congrArg (LogarithmicForm D W) h)
          (logFormRestrict D hWV _ a.val)) = 0
        rw [cast_restrict D hWV h]
        have hcomp := LinearMap.congr_fun (Sec02PointwiseResidueRestriction.restriction
          (D := D) (I := I) (q := q) hWV (residueSections D I q V) (residueSections D I q W)
          (residueSections_local_formula D I q V) (residueSections_local_formula D I q W))
          (cast (congrArg (LogarithmicForm D V) h) a.val)
        refine hcomp.symm.trans ?_
        change logFormRestrict (intersectionBoundary D I).divisor (stratumRestriction D I hWV) q
          (residueSections D I q V (cast (congrArg (LogarithmicForm D V) h) a.val)) = 0
        rw [hres I hI q h, map_zero]
      obtain ⟨U, hUW, hxU, f, hf⟩ := Sec02ResidueKernelLocal.lower_expression_of_zero_residues
        c W hxW hWsrc aW e heW (residueSections D) (residueSections_local_formula D) hRW
      have hUV : U ≤ V := hUW.trans hWV
      have hset : (U : Set X.space) = (V : Set X.space) ∩ U := (inter_eq_right.mpr hUV).symm
      refine ⟨c, U, hxU, fun _ hz => hWsrc (hUW hz),
        cast (congrArg (fun A => LocalLogExpression c A (q + (m + 1)) m) hset) f, ?_⟩
      intro z hz
      have hzU : z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart := by
        change z ∈ chartDomain X ((U : Set X.space) ∩ D.openComplement) c.chart
        rwa [hset]
      have hzW : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart :=
        ⟨hzU.1, interior_mono (inter_subset_inter_left _ hUW) hzU.2⟩
      have hza : aW.val.val c.chart z = a.val.val.val c.chart z := if_pos hzW
      exact (hza.symm.trans (hf z hzU)).trans (evaluate_cast_domain D c hset f z).symm

#print axioms lower_of_zero_residues

end CodexAIGC.Sec02ResidueSectionKernel
