import CodexAIGCGeneralMixedPurePageVanishing
import CodexAIGCGeneralMixedETwoHodgeFiltration
import CodexAIGCGeneralMixedScalarVanishing

/-! Prepared and unverified: the full pure-page/strictness/vanishing
induction for actual general-coefficient MHCs. Every initial and recursive
condition is derived; no total MHS or page criterion is an extra input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem purePage_strictness_vanishing_induction (t : ℕ) :
    H.HasPurePagePresentation (t+1) ∧
      (∀ a n : ℤ,H.rationalized.weighted.spectralDifferential (t+2) a n = 0 ∧
        H.rationalized.weighted.spectralIncoming (t+2) a n = 0) ∧
      ∀ s : ℕ,s ≤ t+2 → H.native.bifiltered.PageDifferentialStrict s := by
  induction t with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro a n
      refine ⟨H.eTwo_field_finite a n,?_⟩
      letI := H.eTwo_field_finite a n
      exact ⟨H.eTwoHodge a n,H.eTwoHodge_isWeight a n,
        fun p => H.eTwoHodge_scalar_inductive_step a n p⟩
    · intro a n
      exact ⟨H.eTwo_differential_eq_zero a n,H.eTwo_incoming_eq_zero a n⟩
    · intro s hs
      have h : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases h with h | h | h
      · subst s
        exact H.nativePageDifferentialStrict_zero
      · subst s
        exact H.nativePageDifferentialStrict_one
      · subst s
        exact H.nativePageDifferentialStrict_two
  | succ t ih =>
    rcases ih with ⟨hp,hzero,hstrict⟩
    have hpnext : H.HasPurePagePresentation ((t+1)+1) := by
      intro a n
      obtain ⟨hfinite,A,hA,hF⟩ := hp a n
      letI := hfinite
      exact H.purePage_succ_of_vanishing (t+1) a n A hA hF
        (hzero a n).1 (hzero a n).2
    have hcomp : ∀ a n p : ℤ,
        (H.native.bifiltered.pageDirectFiltration (((t+1)+1)+1) a n).step p =
          (H.native.bifiltered.pageInductiveFiltration (((t+1)+1)+1) a n).step p := by
      intro a n p
      apply H.native.bifiltered.pageDirect_eq_inductive_of_strict
      intro s hs
      exact hstrict s (by omega)
    have hnextzero : ∀ a n : ℤ,
        H.rationalized.weighted.spectralDifferential ((t+1)+2) a n = 0 ∧
          H.rationalized.weighted.spectralIncoming ((t+1)+2) a n = 0 := by
      intro a n
      exact H.higherPage_zero_of_pure_presentation ((t+1)+1) (by omega)
        hpnext hcomp a n
    refine ⟨hpnext,hnextzero,?_⟩
    intro s hs
    by_cases hold : s ≤ t+2
    · exact hstrict s hold
    · have he : s=(t+1)+2 := by omega
      subst s
      intro a n p
      have hz := H.native_positive_differential_eq_zero ((t+1)+1) a n
        (hnextzero a n).1
      rw [hz]
      simp

theorem spectralDifferentials_vanish_from_two (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    H.rationalized.weighted.spectralDifferential r a n = 0 ∧
      H.rationalized.weighted.spectralIncoming r a n = 0 := by
  have h := (H.purePage_strictness_vanishing_induction (r-2)).2.1 a n
  have he : r-2+2=r := by omega
  rw [he] at h
  exact h

theorem nativePageDifferentialStrict_all (r : ℕ) :
    H.native.bifiltered.PageDifferentialStrict r := by
  by_cases hzero : r=0
  · subst r
    exact H.nativePageDifferentialStrict_zero
  by_cases hone : r=1
  · subst r
    exact H.nativePageDifferentialStrict_one
  exact (H.purePage_strictness_vanishing_induction (r-2)).2.2 r (by omega)

theorem native_direct_eq_inductive_all (r : ℕ) (a n p : ℤ) :
    (H.native.bifiltered.pageDirectFiltration r a n).step p =
      (H.native.bifiltered.pageInductiveFiltration r a n).step p := by
  apply H.native.bifiltered.pageDirect_eq_inductive_of_strict r
  intro s _
  exact H.nativePageDifferentialStrict_all s

theorem purePagePresentation_from_two (r : ℕ) (hr : 2 ≤ r) :
    H.HasPurePagePresentation (r-1) := by
  have h := (H.purePage_strictness_vanishing_induction (r-2)).1
  have he : (r-2)+1=r-1 := by omega
  rw [he] at h
  exact h

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
