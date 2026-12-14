import CodexAIGCGeneralMixedETwoVanishing

/-! Prepared and unverified: genuine scalar equivalences transfer actual
field-page vanishing to native complex-page vanishing. No original-torsion
map is inferred to vanish. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem native_positive_differential_eq_zero (t : ℕ) (a n : ℤ)
    (hz : H.rationalized.weighted.spectralDifferential (t+1) a n = 0) :
    H.native.bifiltered.toWeightedCochainComplex.spectralDifferential (t+1) a n = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (H.positivePageScalarEquiv t a n).surjective y
  have h := LinearMap.congr_fun (H.positivePageScalarEquiv_differential t a n) x
  rw [hz,LinearMap.baseChange_zero] at h
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,map_zero] at h
  exact h.symm

theorem native_positive_incoming_eq_zero (t : ℕ) (a n : ℤ)
    (hz : H.rationalized.weighted.spectralIncoming (t+1) a n = 0) :
    H.native.bifiltered.toWeightedCochainComplex.spectralIncoming (t+1) a n = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (H.positivePageScalarEquiv t (a+((t+1:ℕ):ℤ)) (n-1)).surjective y
  have h := LinearMap.congr_fun (H.positivePageScalarEquiv_incoming t a n) x
  rw [hz,LinearMap.baseChange_zero] at h
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,map_zero] at h
  exact h.symm

theorem native_eTwo_differential_eq_zero (a n : ℤ) :
    H.native.bifiltered.toWeightedCochainComplex.spectralDifferential 2 a n = 0 :=
  H.native_positive_differential_eq_zero 1 a n (H.eTwo_differential_eq_zero a n)

theorem native_eTwo_incoming_eq_zero (a n : ℤ) :
    H.native.bifiltered.toWeightedCochainComplex.spectralIncoming 2 a n = 0 :=
  H.native_positive_incoming_eq_zero 1 a n (H.eTwo_incoming_eq_zero a n)

theorem nativePageDifferentialStrict_two :
    H.native.bifiltered.PageDifferentialStrict 2 := by
  intro a n p
  rw [H.native_eTwo_differential_eq_zero a n]
  simp

theorem eThree_native_direct_eq_inductive (a n p : ℤ) :
    (H.native.bifiltered.pageDirectFiltration 3 a n).step p =
      (H.native.bifiltered.pageInductiveFiltration 3 a n).step p := by
  apply H.native.bifiltered.pageDirect_eq_inductive_of_strict 3
  intro s hs
  have h : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases h with h | h | h
  · subst s
    exact H.nativePageDifferentialStrict_zero
  · subst s
    exact H.nativePageDifferentialStrict_one
  · subst s
    exact H.nativePageDifferentialStrict_two

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
