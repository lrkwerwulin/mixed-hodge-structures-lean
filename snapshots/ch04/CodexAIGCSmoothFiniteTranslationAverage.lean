import CodexAIGCSmoothTranslationAverage

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff Interval Topology

namespace CodexAIGCSmoothFiniteTranslationAverage

open CodexAIGCSmoothTranslationAverage
open CodexAIGC.ConstantVectorFormContraction
open CodexAIGC.MixedHodge.RadialForms

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℕ}

private theorem average_shift {U : Set E} (v w : E)
    (a : E → E [⋀^Fin (p+1)]→L[ℝ] F)
    (hV : ∀ x ∈ U, ∀ t : ℝ, x + t • v ∈ U)
    (hP : ∀ x ∈ U, a (x + w) = a x) {x : E} (hx : x ∈ U) :
    average v a (x+w) = average v a x := by
  apply intervalIntegral.integral_congr
  intro t _
  change a (x + w + t • v) = a (x + t • v)
  rw [show x + w + t • v = x + t • v + w by abel]
  exact hP _ (hV x hx t)

private theorem homotopy_shift {U : Set E} (v w : E)
    (a : E → E [⋀^Fin (p+1)]→L[ℝ] F)
    (hV : ∀ x ∈ U, ∀ t : ℝ, x + t • v ∈ U)
    (hP : ∀ x ∈ U, a (x + w) = a x) {x : E} (hx : x ∈ U) :
    homotopy v a (x+w) = homotopy v a x := by
  change (∫ t : ℝ in (0 : ℝ)..1, (1-t) • contraction v (a (x+w+t • v))) =
    ∫ t : ℝ in (0 : ℝ)..1, (1-t) • contraction v (a (x+t • v))
  apply intervalIntegral.integral_congr
  intro t _
  change (1-t) • contraction v (a (x+w+t • v)) = (1-t) • contraction v (a (x+t • v))
  rw [show x + w + t • v = x + t • v + w by abel, hP _ (hV x hx t)]

private theorem average_smooth {U : Set E} (hU : IsOpen U) (v : E)
    (a : E → E [⋀^Fin (p+1)]→L[ℝ] F)
    (hV : ∀ x ∈ U, ∀ t : ℝ, x + t • v ∈ U)
    (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (average v a) U := by
  let T (z : ℝ × E) := z.2 + z.1 • v
  let Ω := T ⁻¹' U
  have hT : ContDiff ℝ ∞ T := contDiff_snd.add (contDiff_fst.smul contDiff_const)
  exact compact_parameter_integral_contDiffOn (hU.preimage hT.continuous) hU
    (a ∘ T) (ha.comp hT.contDiffOn fun _ h => h)
    (fun z hz => hV z.2 hz.2 z.1)

set_option maxHeartbeats 2000000 in
/-- A closed form periodic under a finite family of directions is cohomologous
to a form invariant along the full real translations in each direction.
The primitive is periodic under the original family. -/
theorem exists_invariant {U : Set E} (hU : IsOpen U)
    (S : Finset ι) (v : ι → E)
    (hV : ∀ i ∈ S, ∀ x ∈ U, ∀ t : ℝ, x + t • v i ∈ U)
    (a : E → E [⋀^Fin (p+1)]→L[ℝ] F)
    (ha : ContDiffOn ℝ ∞ a U) (hClosed : EqOn (extDeriv a) 0 U)
    (hP : ∀ i ∈ S, ∀ x ∈ U, a (x+v i) = a x) :
    ∃ (b : E → E [⋀^Fin p]→L[ℝ] F) (c : E → E [⋀^Fin (p+1)]→L[ℝ] F),
      ContDiffOn ℝ ∞ b U ∧ ContDiffOn ℝ ∞ c U ∧ EqOn (extDeriv c) 0 U ∧
      EqOn c (a + extDeriv b) U ∧
      (∀ i ∈ S, ∀ x ∈ U, b (x+v i) = b x) ∧
      (∀ i ∈ S, ∀ x ∈ U, ∀ t : ℝ, c (x+t • v i) = c x) := by
  classical
  have hAux (J : Finset ι) (hJ : J ⊆ S) :
      ∃ (b : E → E [⋀^Fin p]→L[ℝ] F) (c : E → E [⋀^Fin (p+1)]→L[ℝ] F),
        ContDiffOn ℝ ∞ b U ∧ ContDiffOn ℝ ∞ c U ∧ EqOn (extDeriv c) 0 U ∧
        EqOn c (a + extDeriv b) U ∧
        (∀ i ∈ S, ∀ x ∈ U, b (x+v i) = b x) ∧
        (∀ i ∈ S, ∀ x ∈ U, c (x+v i) = c x) ∧
        (∀ i ∈ J, ∀ x ∈ U, ∀ t : ℝ, c (x+t • v i) = c x) := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨0,a,contDiffOn_const,ha,hClosed,?_,?_,hP,?_⟩
      · intro x hx
        change a x = a x + extDeriv (0 : E → E [⋀^Fin p]→L[ℝ] F) x
        rw [extDeriv, fderiv_zero]
        change a x = a x + (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := p) ℝ E F) 0
        rw [map_zero, add_zero]
      · intros
        rfl
      · simp
    | @insert i J hi ih =>
      have hiS : i ∈ S := hJ (Finset.mem_insert_self i J)
      have hJS : J ⊆ S := fun j hj => hJ (Finset.mem_insert_of_mem hj)
      obtain ⟨b,c,hb,hc,hcD,hEq,hbP,hcP,hcInv⟩ := ih hJS
      let g := homotopy (v i) c
      let d := average (v i) c
      obtain ⟨hg,hgD⟩ := closed_homotopy hU (v i) c (hV i hiS) hc hcD
      have hd := average_smooth hU (v i) c (hV i hiS) hc
      have hdEq : EqOn d (c + extDeriv g) U := by
        intro x hx
        have h := hgD hx
        change extDeriv g x = d x - c x at h
        change d x = c x + extDeriv g x
        rw [h]
        abel
      refine ⟨b+g,d,hb.add hg,hd,?_,?_,?_,?_,?_⟩
      · intro x hx
        have h : d =ᶠ[𝓝 x] (c + extDeriv g) :=
          Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => hdEq hy)
        have hs : ContDiffAt ℝ 2 g x := (hg.contDiffAt (hU.mem_nhds hx)).of_le (by
          change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
          exact WithTop.coe_le_coe.mpr le_top)
        rw [h.extDeriv_eq, extDeriv_add
          ((hc.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
        · simp only [hcD hx, Pi.zero_apply, zero_add]
          exact extDeriv_extDeriv_apply hs (by simp)
        · let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := p) ℝ E F
          exact L.differentiableAt.comp _ (hs.fderiv_right
            (show (1 : WithTop ℕ∞)+1 ≤ 2 by norm_num)).differentiableAt_one
      · intro x hx
        change d x = a x + extDeriv (b+g) x
        rw [hdEq hx, extDeriv_add
          ((hb.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
          ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
        change c x + extDeriv g x = a x + (extDeriv b x + extDeriv g x)
        rw [hEq hx]
        simp [add_assoc]
      · intro j hj x hx
        change b (x+v j) + g (x+v j) = b x + g x
        rw [hbP j hj x hx]
        exact congrArg (b x + ·) (homotopy_shift (v i) (v j) c (hV i hiS) (hcP j hj) hx)
      · intro j hj x hx
        exact average_shift (v i) (v j) c (hV i hiS) (hcP j hj) hx
      · intro j hj x hx t
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact average_invariant (v j) c (hV j hiS) (hcP j hiS) hx t
        · exact average_shift (v i) (t • v j) c (hV i hiS) (fun y hy => hcInv j hj y hy t) hx
  obtain ⟨b,c,hb,hc,hD,hEq,hbP,_,hcInv⟩ := hAux S Subset.rfl
  exact ⟨b,c,hb,hc,hD,hEq,hbP,hcInv⟩

#print axioms exists_invariant

end CodexAIGCSmoothFiniteTranslationAverage
