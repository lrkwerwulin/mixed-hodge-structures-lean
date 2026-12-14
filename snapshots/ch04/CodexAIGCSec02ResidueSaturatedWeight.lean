import CodexAIGCSec02ResidueLowerWeightAnalytic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.Sec02ResidueSaturatedWeight

open ComplexAnalysis StacksLogLocalGenerationProbe

private def firstSlots {p : ℕ} (σ : Equiv.Perm (Fin (p + 1))) : Fin p ↪ Fin (p + 1) :=
  (Fin.castSuccEmb : Fin p ↪ Fin (p + 1)).trans σ.toEmbedding

private def remainingNormals {p : ℕ} (σ : Equiv.Perm (Fin (p + 1))) (s : Finset (Fin (p + 1))) :
    Finset (Fin p) :=
  (s.erase (σ (Fin.last p))).preimage (firstSlots σ) (firstSlots σ).injective.injOn

private theorem remaining_mem {p : ℕ} (σ : Equiv.Perm (Fin (p + 1)))
    (s : Finset (Fin (p + 1))) {i : Fin p} (hi : i ∈ remainingNormals σ s) :
    firstSlots σ i ∈ s :=
  Finset.mem_of_mem_erase (Finset.mem_preimage.mp hi)

private theorem remaining_card {p : ℕ} (σ : Equiv.Perm (Fin (p + 1)))
    (s : Finset (Fin (p + 1))) :
    (remainingNormals σ s).card = (s.erase (σ (Fin.last p))).card := by
  classical
  have h : ∀ i ∈ s.erase (σ (Fin.last p)), i ∈ Set.range (firstSlots σ) := by
    intro i hi
    have hn : σ.symm i ≠ Fin.last p := by
      intro he
      exact (Finset.mem_erase.mp hi).1 (by rw [← he, Equiv.apply_symm_apply])
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hn
    refine ⟨j, ?_⟩
    change σ j.castSucc = i
    rw [hj, Equiv.apply_symm_apply]
  rw [remainingNormals, Finset.card_preimage, Finset.filter_true_of_mem h]

/-- Evaluate a local logarithmic expression using the specified scaling on
regular coefficients and the coordinate covectors on its displayed log factors. -/
def scaledExpression {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    (T : Coordinates X →L[ℂ] Coordinates X) :
    ∀ {p m : ℕ}, LocalLogExpression c V p m → Coordinates X → Alt X p
  | _, _, .ordinary _ a, z => (a.val c.chart z).compContinuousLinearMap T
  | _, _, .add a b, z => scaledExpression T a z + scaledExpression T b z
  | _, _, .scale r a, z => r • scaledExpression T a z
  | _, _, .logFactor i a, z => localWedge X (scaledExpression T a z)
      (dlogCoordinate X (Fin.castLE c.branches_le i) (fun _ => 1))
  | _, _, .increase a, z => scaledExpression T a z

theorem scaledExpression_normalized {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    {p m : ℕ} (e : LocalLogExpression c V p m) (z : Coordinates X) :
    scaledExpression (logCoordinateScaling (branches c) z) e z =
      Sec02ResidueLowerWeight.normalizedExpression e z := by
  induction e <;> simp_all only [scaledExpression, Sec02ResidueLowerWeight.normalizedExpression]

private theorem scaled_zero {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    {p m : ℕ} (e : LocalLogExpression c V p m) (z : Coordinates X)
    (T : Coordinates X →L[ℂ] Coordinates X) :
    ∀ (v : Fin p → Coordinates X) (s : Finset (Fin p)),
      m < s.card → (∀ i ∈ s, T (v i) = 0) → scaledExpression T e z v = 0 := by
  classical
  induction e with
  | ordinary p a =>
    intro v s hs hz
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hs
    exact (a.val c.chart z).toAlternatingMap.map_coord_zero i (hz i hi)
  | add a b ha hb =>
    intro v s hs hz
    simp only [scaledExpression, ContinuousAlternatingMap.add_apply, ha v s hs hz, hb v s hs hz, add_zero]
  | scale r a ha =>
    intro v s hs hz
    simp only [scaledExpression, ContinuousAlternatingMap.smul_apply, ha v s hs hz, smul_zero]
  | increase a ha =>
    intro v s hs hz
    exact ha v s (by omega) hz
  | logFactor i a ha =>
    intro v s hs hz
    simp only [scaledExpression, localWedge_apply, wedgeValue]
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro σ _
    let u := remainingNormals σ s
    have hc : s.card ≤ u.card + 1 := by
      change s.card ≤ (remainingNormals σ s).card + 1
      rw [remaining_card]
      by_cases hi : σ (Fin.last _) ∈ s
      · exact (Finset.card_erase_add_one hi).ge
      · rw [Finset.erase_eq_of_notMem hi]
        omega
    have h₀ := ha (v ∘ firstSlots σ) u (by omega) (fun j hj => hz _ (remaining_mem σ s hj))
    change (Equiv.Perm.sign σ : ℤ) * scaledExpression T a z (v ∘ firstSlots σ) * _ = 0
    rw [h₀, mul_zero, zero_mul]

set_option maxHeartbeats 580000 in
/-- If the selected normal slots consume the full logarithmic weight, their
input vectors and the scaled vectors determine the value. -/
theorem scaledExpression_eq_of_normal_slots {X : AnalyticManifold}
    {D : SimpleNormalCrossingDivisor X} {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    {p m : ℕ} (e : LocalLogExpression c V p m) (z : Coordinates X)
    (T U : Coordinates X →L[ℂ] Coordinates X) :
    ∀ (v w : Fin p → Coordinates X) (s : Finset (Fin p)), m ≤ s.card →
      (∀ i ∈ s, T (v i) = 0) → (∀ i ∈ s, v i = w i) →
      (∀ i, T (v i) = U (w i)) → scaledExpression T e z v = scaledExpression U e z w := by
  classical
  induction e with
  | ordinary p a =>
    intro v w s hs hk he hu
    change a.val c.chart z (fun i => T (v i)) = a.val c.chart z (fun i => U (w i))
    rw [funext hu]
  | add a b ha hb =>
    intro v w s hs hk he hu
    simp only [scaledExpression, ContinuousAlternatingMap.add_apply, ha v w s hs hk he hu, hb v w s hs hk he hu]
  | scale r a ha =>
    intro v w s hs hk he hu
    simp only [scaledExpression, ContinuousAlternatingMap.smul_apply, ha v w s hs hk he hu]
  | increase a ha =>
    intro v w s hs hk he hu
    exact ha v w s (by omega) hk he hu
  | @logFactor p m i a ha =>
    intro v w s hs hk he hu
    simp only [scaledExpression, localWedge_apply, wedgeValue]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    let f := firstSlots σ
    let l := σ (Fin.last p)
    let r := remainingNormals σ s
    have hc : r.card = (s.erase l).card := remaining_card σ s
    have hkv (j : Fin p) (hj : j ∈ r) : T ((v ∘ f) j) = 0 := hk _ (remaining_mem σ s hj)
    have hkw (j : Fin p) (hj : j ∈ r) : U ((w ∘ f) j) = 0 := (hu (f j)).symm.trans (hkv j hj)
    change (Equiv.Perm.sign σ : ℤ) * scaledExpression T a z (v ∘ f) * _ =
      (Equiv.Perm.sign σ : ℤ) * scaledExpression U a z (w ∘ f) * _
    by_cases hl : l ∈ s
    · have hcard := Finset.card_erase_add_one hl
      have hh := ha (v ∘ f) (w ∘ f) r (by omega) hkv (fun j hj => he _ (remaining_mem σ s hj))
        (fun j => hu (f j))
      have ht : (fun j : Fin 1 => v (σ (Fin.natAdd p j))) =
          (fun j : Fin 1 => w (σ (Fin.natAdd p j))) := by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        have hp : Fin.natAdd p (0 : Fin 1) = Fin.last p := Fin.ext rfl
        rw [hp]
        exact he l hl
      rw [hh, ht]
    · have hc' : m < r.card := by rw [hc, Finset.erase_eq_of_notMem hl]; omega
      rw [scaled_zero a z T (v ∘ f) r hc' hkv, scaled_zero a z U (w ∘ f) r hc' hkw]
      simp only [mul_zero, zero_mul]

/-- Scaling the regular coefficients by an analytic family preserves the
analyticity of the normalized local logarithmic expression. -/
theorem scaledExpression_analyticAt {X : AnalyticManifold}
    {D : SimpleNormalCrossingDivisor X} {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    {p m : ℕ} (e : LocalLogExpression c V p m)
    (T : Coordinates X → Coordinates X →L[ℂ] Coordinates X) {z : Coordinates X}
    (hz : z ∈ chartDomain X V c.chart) (hT : AnalyticAt ℂ T z) :
    AnalyticAt ℂ (fun u => scaledExpression (T u) e u) z := by
  induction e with
  | ordinary p a => exact AnalyticAlternatingPullback.analyticAt p (a.property.2 c.chart z hz) hT
  | add a b ha hb => exact ha.add hb
  | scale r a ha => exact (analyticAt_const (v := r)).smul ha
  | logFactor i a ha =>
    let b : Alt X 1 := dlogCoordinate X (Fin.castLE c.branches_le i) (fun _ => 1)
    change AnalyticAt ℂ (fun u => localWedge X (scaledExpression (T u) a u) b) z
    simp only [Sec02ResidueLowerWeight.localWedge_eq]
    exact (ComplexAlternatingWedge.analyticAt _ _ _).comp₂ ha analyticAt_const
  | increase a ha => exact ha

#print axioms scaledExpression_analyticAt
#print axioms scaledExpression_eq_of_normal_slots
#print axioms scaledExpression_normalized

end CodexAIGC.Sec02ResidueSaturatedWeight

