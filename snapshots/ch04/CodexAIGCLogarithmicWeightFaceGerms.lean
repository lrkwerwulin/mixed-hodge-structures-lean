import CodexAIGCLogarithmicCoordinateWeight
import CodexAIGCAnalyticCoordinateFaceDensity

noncomputable section
set_option autoImplicit false

open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicWeightFaceGerms

open AlternatingCoordinateExpansion LogarithmicCoordinateWeight

variable {d : ℕ}

def numerator (B : Finset (Fin d)) (A : Finset (Finset (Fin d)))
    (g : Finset (Fin d) → E d → ℂ) (z : E d) : ℂ :=
  ∑ K ∈ A, (∏ i ∈ B \ K, z i) * g K z

private theorem analyticAt_coordinateProduct (B : Finset (Fin d)) (x : E d) :
    AnalyticAt ℂ (fun z : E d => ∏ i ∈ B, z i) x := by
  induction B using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (1 : ℂ)) x)
  | @insert i B hi ih =>
    have h : AnalyticAt ℂ (fun z : E d => z i) x :=
      (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt x
    have he : (fun z : E d => ∏ k ∈ insert i B, z k) =
        (fun z => z i) * (fun z => ∏ k ∈ B, z k) := by
      funext z
      exact Finset.prod_insert hi
    rw [he]
    exact h.mul ih

theorem analyticAt_numerator (B : Finset (Fin d)) (A : Finset (Finset (Fin d)))
    (g : Finset (Fin d) → E d → ℂ) (x : E d) (hg : ∀ K ∈ A, AnalyticAt ℂ (g K) x) :
    AnalyticAt ℂ (numerator B A g) x := by
  induction A using Finset.induction_on with
  | empty =>
    have he : numerator B ∅ g = fun _ => 0 := funext (fun z => by simp [numerator])
    rw [he]
    exact analyticAt_const
  | @insert K A hK ih =>
    have h := (analyticAt_coordinateProduct (B \ K) x).mul (hg K (Finset.mem_insert_self K A))
    have h' := ih (fun L hL => hg L (Finset.mem_insert_of_mem hL))
    have he : numerator B (insert K A) g =
        ((fun z => ∏ i ∈ B \ K, z i) * g K) + numerator B A g := by
      funext z
      simp [numerator, Finset.sum_insert hK]
    rw [he]
    exact h.add h'

/-- Clearing denominators determines the analytic numerator germ uniquely,
even when its expression in coordinate monomials is not unique. -/
theorem numerator_germ_eq (B : Finset (Fin d)) (A C : Finset (Finset (Fin d)))
    {x : E d} {a b : Finset (Fin d) → E d → ℂ}
    (ha : ∀ K ∈ A, AnalyticAt ℂ (a K) x) (hb : ∀ K ∈ C, AnalyticAt ℂ (b K) x)
    (h : ∀ᶠ z in 𝓝 x, (∀ i ∈ B, z i ≠ 0) → numerator B A a z = numerator B C b z) :
    numerator B A a =ᶠ[𝓝 x] numerator B C b := by
  have hAc := (analyticAt_numerator B A a x ha).eventually_continuousAt
  have hBc := (analyticAt_numerator B C b x hb).eventually_continuousAt
  filter_upwards [hAc, hBc, h.eventually_nhds] with y hA hB he
  apply sub_eq_zero.mp
  apply AnalyticCoordinateFaceDensity.extend_zero ∅ (by simp) (hA.sub hB)
  filter_upwards [he] with z hz hreg
  exact sub_eq_zero.mpr (hz (fun i _ => hreg.2 i (by simp)))

/-- If multiplication by the complementary coordinates makes two analytic
coefficients agree on a face, their restrictions to the face agree. -/
theorem coefficient_germ_eq (B J : Finset (Fin d)) {x : E d} {a b : E d → ℂ}
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (h : ∀ᶠ z in 𝓝 x, (∀ i ∈ J, z i = 0) →
      (∏ i ∈ B \ J, z i) * a z = (∏ i ∈ B \ J, z i) * b z) :
    ∀ᶠ z in 𝓝 x, (∀ i ∈ J, z i = 0) → a z = b z := by
  filter_upwards [ha.eventually_continuousAt, hb.eventually_continuousAt, h.eventually_nhds]
    with y hA hB he hy
  apply sub_eq_zero.mp
  apply AnalyticCoordinateFaceDensity.extend_zero J hy (hA.sub hB)
  filter_upwards [he] with z hz hreg
  have hn : (∏ i ∈ B \ J, z i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i hi => hreg.2 i (Finset.mem_sdiff.1 hi).2)
  exact sub_eq_zero.mpr (mul_left_cancel₀ hn (hz hreg.1))

/-- Two expansions of the same normalized coefficient induce the same
top-weight coefficient germs on each face. -/
theorem top_coefficient_germ_eq (B J : Finset (Fin d)) {x : E d}
    {a b : Finset (Fin d) → E d → ℂ}
    (hJB : J ⊆ B) (ha : ∀ K ∈ allowed B J.card, AnalyticAt ℂ (a K) x)
    (hb : ∀ K ∈ allowed B J.card, AnalyticAt ℂ (b K) x)
    (h : ∀ᶠ z in 𝓝 x, (∀ i ∈ B, z i ≠ 0) →
      numerator B (allowed B J.card) a z = numerator B (allowed B J.card) b z) :
    ∀ᶠ z in 𝓝 x, (∀ i ∈ J, z i = 0) → a J z = b J z := by
  let A := allowed B J.card
  have hJ : J ∈ A := mem_allowed.2 ⟨hJB, le_rfl⟩
  have hcard (K : Finset (Fin d)) (hK : K ∈ A) : K.card ≤ J.card :=
    (mem_allowed.1 hK).2
  apply coefficient_germ_eq B J (ha J hJ) (hb J hJ)
  filter_upwards [numerator_germ_eq B A A ha hb h] with z hz hzJ
  exact (LogarithmicFaceMonomials.on_face A hJ hJB hcard hzJ (fun K => a K z)).symm.trans
    (hz.trans (LogarithmicFaceMonomials.on_face A hJ hJB hcard hzJ (fun K => b K z)))

/-- A drop in weight forces every coefficient on a maximal coordinate
face to vanish along that face. -/
theorem face_zero_of_lower (B J : Finset (Fin d)) (m : ℕ) {x : E d}
    {f : E d → ℂ} {a : Finset (Fin d) → E d → ℂ}
    (hJB : J ⊆ B) (hJm : J.card = m+1)
    (ha : ∀ K ∈ allowed B (m+1), AnalyticAt ℂ (a K) x)
    (hf : ∀ᶠ z in 𝓝 x, (∀ i ∈ B, z i ≠ 0) →
      (∏ i ∈ B, z i) * f z = numerator B (allowed B (m+1)) a z)
    (hlow : Expansion B m x f) :
    ∀ᶠ z in 𝓝 x, (∀ i ∈ J, z i = 0) → a J z = 0 := by
  obtain ⟨b, hb, he⟩ := hlow
  have hnum : ∀ᶠ z in 𝓝 x, (∀ i ∈ B, z i ≠ 0) →
      numerator B (allowed B (m+1)) a z = numerator B (allowed B m) b z := by
    filter_upwards [hf, he] with z hA hB hz
    exact (hA hz).symm.trans (hB hz)
  have hJ : J ∈ allowed B (m+1) := mem_allowed.2 ⟨hJB, hJm.le⟩
  have hc₁ (K : Finset (Fin d)) (hK : K ∈ allowed B (m+1)) : K.card ≤ J.card :=
    (mem_allowed.1 hK).2.trans hJm.ge
  have hc₂ (K : Finset (Fin d)) (hK : K ∈ allowed B m) : K.card < J.card := by
    rw [hJm]
    exact Nat.lt_succ_of_le (mem_allowed.1 hK).2
  have h := coefficient_germ_eq B J (ha J hJ)
    (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
  apply h
  filter_upwards [numerator_germ_eq B (allowed B (m+1)) (allowed B m) ha hb hnum]
    with z hz hzJ
  rw [mul_zero]
  exact (LogarithmicFaceMonomials.on_face (allowed B (m+1)) hJ hJB hc₁ hzJ (fun K => a K z)).symm.trans
    (hz.trans (LogarithmicFaceMonomials.lower_weight (allowed B m) hJB hc₂ hzJ (fun K => b K z)))

#print axioms numerator_germ_eq
#print axioms top_coefficient_germ_eq
#print axioms face_zero_of_lower

end CodexAIGC.LogarithmicWeightFaceGerms
