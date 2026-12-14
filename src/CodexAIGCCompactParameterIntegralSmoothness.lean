import CodexAIGCCompactParameterIntegralDerivative

/-! All finite derivative orders, hence C∞,
for an actual compact-interval Bochner parameter integral. The codomain
is allowed to be infinite-dimensional; only the spatial parameter is
finite-dimensional. The universe is shared to close induction under CLM. -/
open scoped ContDiff Topology Interval
namespace CodexAIGC.MixedHodge.RadialForms
open Set MeasureTheory
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Polymorphic induction allows the next codomain to be E →L[ℝ] F. -/
lemma compact_parameter_integral_contDiffOn_nat (n : ℕ) :
    ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (Ω : Set (ℝ × E)) (U : Set E), IsOpen Ω → IsOpen U →
      ∀ (f : ℝ × E → F), ContDiffOn ℝ ∞ f Ω →
      Icc (0 : ℝ) 1 ×ˢ U ⊆ Ω →
      ContDiffOn ℝ n (fun x => ∫ t : ℝ in (0 : ℝ)..1, f (t, x)) U := by
  induction n with
  | zero =>
      intro F _ _ _ Ω U hΩ hU f hf hsub
      apply contDiffOn_zero.mpr
      intro x hx
      exact (compact_parameter_integral_hasFDerivAt hΩ hU f hf hsub hx).continuousAt.continuousWithinAt
  | succ n ih =>
      intro F _ _ _ Ω U hΩ hU f hf hsub
      have hd : DifferentiableOn ℝ
          (fun x => ∫ t : ℝ in (0 : ℝ)..1, f (t, x)) U := by
        intro x hx
        exact (compact_parameter_integral_hasFDerivAt hΩ hU f hf hsub hx).differentiableAt.differentiableWithinAt
      have hp := parameterDerivative_contDiffOn hΩ f hf
      have hi := ih (E →L[ℝ] F) Ω U hΩ hU (parameterDerivative f) hp hsub
      have hderiv : ContDiffOn ℝ n
          (fderiv ℝ (fun x => ∫ t : ℝ in (0 : ℝ)..1, f (t, x))) U := by
        apply hi.congr
        intro x hx
        exact (compact_parameter_integral_fderiv hΩ hU f hf hsub hx)
      rw [Nat.cast_add, Nat.cast_one]
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      exact ⟨hd, by simp, hderiv⟩

/-- Joint C∞ regularity on an open neighborhood of the actual interval
product implies C∞ regularity of the integral. No integral smoothness,
derivative domination, or homotopy identity is an assumption. -/
theorem compact_parameter_integral_contDiffOn
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set (ℝ × E)} {U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (hsub : Icc (0 : ℝ) 1 ×ˢ U ⊆ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ t : ℝ in (0 : ℝ)..1, f (t, x)) U := by
  apply contDiffOn_infty.mpr
  intro n
  exact compact_parameter_integral_contDiffOn_nat n F Ω U hΩ hU f hf hsub

end CodexAIGC.MixedHodge.RadialForms


