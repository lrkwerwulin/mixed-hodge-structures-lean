import CodexAIGCGeneralMixedNativeETwoRecursion
import CodexAIGCGeneralMixedNativeGradedHodgeFiltration
import CodexAIGCFiniteFiltrationComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativeGradedCohomology_hodge_iso (a n : ℤ) :
    ∃ t : ℕ, ∃ e : H.native.bifiltered.toWeightedCochainComplex.SpectralPage (t+2) a n ≃ₗ[ℂ]
      (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).Graded a,
      ∀ p : ℤ, ((H.native.bifiltered.pageInductiveFiltration (t+2) a n).step p).map
        e.toLinearMap = (H.nativeGradedCohomologyHodge a n).step p := by
  classical
  let F := H.native.bifiltered.pageInductiveFiltration 2 a n
  let G := H.nativeGradedCohomologyHodge a n
  obtain ⟨l,u,hl,hu⟩ := F.bounded
  obtain ⟨c,d,hc,hd⟩ := G.bounded
  let L := min l c
  let U := max u d
  have hFL : F.step L=⊤ := top_unique (by rw [← hl];exact F.antitone (min_le_left l c))
  have hGL : G.step L=⊤ := top_unique (by rw [← hc];exact G.antitone (min_le_right l c))
  have hFU : F.step U=⊥ := bot_unique (by rw [← hu];exact F.antitone (le_max_left u d))
  have hGU : G.step U=⊥ := bot_unique (by rw [← hd];exact G.antitone (le_max_right u d))
  let Np : ℤ → ℕ := fun p => Classical.choose
    ((H.native.bifiltered.filtrationWeightedSubcomplex p).eventually_stable a n)
  have hpStable p := Classical.choose_spec
    ((H.native.bifiltered.filtrationWeightedSubcomplex p).eventually_stable a n)
  obtain ⟨N,hN⟩ := H.native.bifiltered.toWeightedCochainComplex.eventually_stable a n
  let T := max N ((Finset.Icc L U).sup Np)
  obtain ⟨hZ,hB⟩ := hN (T+2) (by dsimp [T];omega)
  let e := H.native.bifiltered.toWeightedCochainComplex.pageGradedHomologyEquiv (T+2) a n hZ hB
  let J := (H.native.bifiltered.pageInductiveFiltration (T+2) a n).map e.toLinearMap e.surjective
  have hJL : J.step L=⊤ := by
    change ((H.native.bifiltered.pageInductiveFiltration (T+2) a n).step L).map e.toLinearMap=⊤
    rw [H.nativePageToETwo_hodge T a n L,hFL]
    simp [LinearMap.range_eq_top.mpr e.surjective]
  have hJU : J.step U=⊥ := by
    change ((H.native.bifiltered.pageInductiveFiltration (T+2) a n).step U).map e.toLinearMap=⊥
    rw [H.nativePageToETwo_hodge T a n U,hFU]
    simp
  refine ⟨T,e,?_⟩
  intro p
  apply DecreasingFiltration.step_eq_of_finite_interval J G L U hJL hGL hJU hGU
  intro q hq
  have hqN : Np q ≤ T+2 := by
    have hle := Finset.le_sup (f:=Np) hq
    dsimp [T]
    omega
  obtain ⟨hZq,hBq⟩ := hpStable q (T+2) hqN
  exact (H.nativeStablePage_hodge_exact q a n (T+2) hZ hB hZq hBq).trans
    (H.nativeGradedCohomologyHodge_step a n q).symm

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex