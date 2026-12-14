import CodexAIGCGenericSpectralZeroStrictness
import CodexAIGCGeneralMixedEOneStrictness

/-! Prepared, unverified actual E0/E1 strictness and equality of native
E2 direct and recursively induced F. Every strictness premise of the
generic spectral theorem is derived from the actual graded HC data and
E1 pure morphisms, rather than added to the MHC structure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativePageDifferentialStrict_zero :
    H.native.bifiltered.PageDifferentialStrict 0 :=
  H.native.bifiltered.pageDifferentialStrict_zero_of_graded (fun a =>
    H.graded_differential_strict a)

theorem nativePageDifferentialStrict_one :
    H.native.bifiltered.PageDifferentialStrict 1 := by
  have hprev : ∀ s < 1,H.native.bifiltered.PageDifferentialStrict s := by
    intro s hs
    have hsz : s=0 := by omega
    subst s
    exact H.nativePageDifferentialStrict_zero
  intro a n p
  have hs := H.eOneDifferential_native_strict a n p
  have hF := H.native.bifiltered.pageDirect_eq_inductive_of_strict 1 hprev a n p
  have hF' := H.native.bifiltered.pageDirect_eq_inductive_of_strict 1 hprev (a-1) (n+1) p
  change ((H.native.bifiltered.pageInductiveFiltration 1 a n).step p).map
    (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential 1 a n) =
    LinearMap.range (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential 1 a n) ⊓
      (H.native.bifiltered.pageInductiveFiltration 1 (a-1) (n+1)).step p
  rw [hF,hF'] at hs
  exact hs.trans (inf_comm _ _)

theorem eTwo_native_direct_eq_inductive (a n p : ℤ) :
    (H.native.bifiltered.pageDirectFiltration 2 a n).step p =
      (H.native.bifiltered.pageInductiveFiltration 2 a n).step p := by
  apply H.native.bifiltered.pageDirect_eq_inductive_of_strict 2
  intro s hs
  have hcases : s=0 ∨ s=1 := by omega
  rcases hcases with hzero | hone
  · subst s
    exact H.nativePageDifferentialStrict_zero
  · subst s
    exact H.nativePageDifferentialStrict_one

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex