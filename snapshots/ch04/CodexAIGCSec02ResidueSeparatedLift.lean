import CodexAIGCSec02ResidueLocalLift
import CodexAIGCSec02ResidueWedgeOffDiagonal

noncomputable section
set_option autoImplicit false

open TopologicalSpace

namespace CodexAIGC.Sec02ResidueSeparatedLift

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueRestriction

private theorem cast_log_zero {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (U : Opens X.space) {p p' : ℕ} (h : p = p') :
    cast (congrArg (LogarithmicForm D U) h) (0 : LogarithmicForm D U p) = 0 := by
  cases h
  rfl

/-- An ordinary section on a given intersection has a local lift whose
residue vanishes on all other intersections of the same cardinality. -/
theorem exists_near_ambient {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (q : ℕ) {V : Opens X.space}
    (b : HolomorphicForm (intersectionModel D I).analytic (stratumOpen D I V) q)
    (x : X.space) (hx : x ∈ V) :
    ∃ (U : Opens X.space) (hUV : U ≤ V), x ∈ U ∧
      ∃ a : logWeightSubmodule D U (I.card + q) I.card,
        residueSections D I q U a.val = ordinaryToLogSections (intersectionBoundary D I).divisor
          (stratumOpen D I U) q
          (formRestrict (intersectionModel D I).analytic (stratumRestriction D I hUV) q b) ∧
        ∀ (J : Finset (Fin D.count)) (hcard : I.card = J.card), J ≠ I →
          residueSections D J q U
            (cast (congrArg (LogarithmicForm D U) (congrArg (· + q) hcard)) a.val) = 0 := by
  obtain ⟨U, hUV, hxU, a, ha, hcases⟩ := Sec02ResidueLocalLift.exists_near_ambient_cases b x hx
  refine ⟨U, hUV, hxU, a, ha, ?_⟩
  intro J hcard hJI
  rcases hcases with hzero | ⟨t, c, hsrc, B, hwedge⟩
  · rw [hzero]
    let hdegree := congrArg (fun n : ℕ => n + q) hcard
    change residueSections D J q U (cast (congrArg (LogarithmicForm D U) hdegree)
      (0 : LogarithmicForm D U (I.card + q))) = 0
    exact (congrArg (residueSections D J q U) (cast_log_zero D U hdegree)).trans
      ((residueSections D J q U).map_zero)
  · rw [hwedge]
    exact Sec02ResidueWedgeOffDiagonal.other_residue_zero c hsrc hcard hJI B
      (residueSections D J q U) (residueSections_local_formula D J q U)

#print axioms exists_near_ambient

end CodexAIGC.Sec02ResidueSeparatedLift
