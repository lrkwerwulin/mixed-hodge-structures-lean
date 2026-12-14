import CodexAIGCNativeFiltrationFiniteDegreeBounds
import CodexAIGCNativeSheafHodgeQuotientLowerBound

/-! Prepared and unverified: actual finite degree windows give increasing
step and quotient lower bounds, and decreasing step lower bounds. These
are source filtration properties, with no bound uniform over all degrees. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
variable {R : Type} [CommRing R] {X : TopCat} {K : Complex R X}

theorem Increasing.step_eventually_isStrictlyGE (W : Increasing R X K)
    (N n : ℤ) [K.IsStrictlyGE N] :
    ∃ a : ℤ, ∀ b : ℤ, b ≤ a → (W.step b : Complex R X).IsStrictlyGE (n+1) := by
  classical
  obtain ⟨a,ha⟩ := W.finite_degree_lower (Finset.Icc N n)
  refine ⟨a, fun b hba => ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  by_cases hiN : i < N
  · exact IsZero.of_mono ((W.step b).arrow.f i)
      (K.isZero_of_isStrictlyGE N i hiN)
  · exact W.zeroStep_of_le i b a hba (ha i (by simp only [Finset.mem_Icc]; omega))

theorem Increasing.quotient_eventually_isStrictlyGE (W : Increasing R X K)
    (N n : ℤ) [K.IsStrictlyGE N] :
    ∃ a : ℤ, ∀ b : ℤ, a ≤ b → (cokernel (W.step b).arrow).IsStrictlyGE (n+1) := by
  classical
  obtain ⟨a,ha⟩ := W.finite_degree_upper (Finset.Icc N n)
  refine ⟨a, fun b hab => ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  let π := cokernel.π (W.step b).arrow
  letI : Epi π := by dsimp [π]; infer_instance
  letI : Epi (π.f i) := inferInstance
  by_cases hiN : i < N
  · exact IsZero.of_epi (π.f i) (K.isZero_of_isStrictlyGE N i hiN)
  · letI : IsIso ((W.step a).arrow.f i) :=
      ha i (by simp only [Finset.mem_Icc]; omega)
    letI : IsIso ((W.step b).arrow.f i) := W.isoStep_of_le i a b hab
    have hc : (W.step b).arrow.f i ≫ π.f i = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun f => f.f i) (cokernel.condition (W.step b).arrow)
    have hz : π.f i = 0 := by
      apply (cancel_epi ((W.step b).arrow.f i)).mp
      simpa using hc
    letI : Epi (0 : K.X i ⟶ (cokernel (W.step b).arrow).X i) := by
      rw [← hz]
      infer_instance
    exact IsZero.of_epi_zero (K.X i) ((cokernel (W.step b).arrow).X i)

theorem Decreasing.step_eventually_isStrictlyGE (F : Decreasing R X K)
    (N n : ℤ) [K.IsStrictlyGE N] :
    ∃ p : ℤ, ∀ q : ℤ, p ≤ q → (F.step q : Complex R X).IsStrictlyGE (n+1) := by
  classical
  choose t ht using F.degree_upper
  obtain ⟨p,hp⟩ := ((Set.finite_Icc N n).image t).bddAbove
  refine ⟨p, fun q hpq => ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  by_cases hiN : i < N
  · exact IsZero.of_mono ((F.step q).arrow.f i)
      (K.isZero_of_isStrictlyGE N i hiN)
  · have htq : t i ≤ q := le_trans (hp ⟨i, ⟨by omega,by omega⟩,rfl⟩) hpq
    exact IsZero.of_mono
      ((Subobject.ofLE (F.step q) (F.step (t i)) (F.antitone htq)).f i) (ht i)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
