import CodexAIGCGeneralMixedZeroNextScalar
import CodexAIGCCoefficientHodgeWeightTransport

/-! A genuine pure-page presentation propagates through actual vanishing
differentials. This is an induction step, not an additional MHC axiom. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem purePage_succ_of_vanishing (t : ℕ) (a n : ℤ)
    [Module.Finite (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage (t+1) a n)]
    (A : CoefficientHodgeStructure (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage (t+1) a n))
    (hA : A.IsWeight (a+n))
    (hF : ∀ p : ℤ,(A.hodge.step p).map (H.positivePageScalarEquiv t a n).toLinearMap =
      (H.native.bifiltered.pageInductiveFiltration (t+1) a n).step p)
    (hd : H.rationalized.weighted.spectralDifferential (t+1) a n = 0)
    (hi : H.rationalized.weighted.spectralIncoming (t+1) a n = 0) :
    ∃ hfinite : Module.Finite (CanonicalRationalization.Carrier R)
        (H.rationalized.weighted.SpectralPage ((t+1)+1) a n),
      letI := hfinite
      ∃ G : CoefficientHodgeStructure (CanonicalRationalization.Carrier R)
          (H.rationalized.weighted.SpectralPage ((t+1)+1) a n),
        G.IsWeight (a+n) ∧ ∀ p : ℤ,
          (G.hodge.step p).map (H.positivePageScalarEquiv (t+1) a n).toLinearMap =
            (H.native.bifiltered.pageInductiveFiltration ((t+1)+1) a n).step p := by
  let K := CanonicalRationalization.Carrier R
  let e := H.rationalized.weighted.vanishingNextPageEquiv (t+1) a n hd hi
  let hdC := H.native_positive_differential_eq_zero t a n hd
  let hiC := H.native_positive_incoming_eq_zero t a n hi
  let d := H.native.bifiltered.toWeightedCochainComplex.vanishingNextPageEquiv
    (t+1) a n hdC hiC
  let hfinite : Module.Finite K
      (H.rationalized.weighted.SpectralPage ((t+1)+1) a n) := Module.Finite.equiv e.symm
  refine ⟨hfinite,?_⟩
  letI := hfinite
  let G := A.transportAlong e.symm
  refine ⟨G,A.transportAlong_isWeight e.symm hA,?_⟩
  intro p
  have hs : G.hodge.step p = (A.hodge.step p).map (e.symm.baseChange K ℂ).toLinearMap :=
    A.transportAlong_hodge_step e.symm p
  have hc : (d.toLinearMap.comp (H.positivePageScalarEquiv (t+1) a n).toLinearMap).comp
      (e.symm.baseChange K ℂ).toLinearMap = (H.positivePageScalarEquiv t a n).toLinearMap := by
    apply LinearMap.ext
    intro x
    have hv := LinearMap.congr_fun (H.vanishingNextPage_scalar_square t a n hd hi)
      ((e.symm.baseChange K ℂ) x)
    change d (H.positivePageScalarEquiv (t+1) a n ((e.symm.baseChange K ℂ) x)) =
      H.positivePageScalarEquiv t a n ((e.baseChange K ℂ) ((e.symm.baseChange K ℂ) x)) at hv
    rw [LinearEquiv.baseChange_symm,LinearEquiv.apply_symm_apply] at hv
    exact hv
  apply Submodule.map_injective_of_injective d.injective
  rw [hs,← Submodule.map_comp,← Submodule.map_comp]
  have hm := congrArg (fun f => (A.hodge.step p).map f) hc
  have hn := H.native.bifiltered.pageInductiveFiltration_succ_of_vanishing
    (t+1) a n p hdC hiC
  exact hm.trans ((hF p).trans (by
    rw [hn]
    exact (Submodule.map_comap_eq_of_surjective d.surjective _).symm))

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
