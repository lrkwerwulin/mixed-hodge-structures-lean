import CodexAIGCGeneralMixedFirstCohomologyNaturality

noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {H G : GeneralCoefficientMixedHodgeComplex R} (f : Hom H G)

theorem rationalizedCohomologyEquiv_baseChange_naturality (n : ℤ)
    (x : ℂ ⊗[CanonicalRationalization.Carrier R]
      (CanonicalRationalization.Carrier R ⊗[R] H.source.complex.homology n)) :
    (G.rationalizedCohomologyEquiv n).baseChange (CanonicalRationalization.Carrier R) ℂ _ _
      (((HomologicalComplex.homologyMap f.source n).hom.baseChange
        (CanonicalRationalization.Carrier R)).baseChange ℂ x) =
    (f.rationalized.cohomologyLinear n).baseChange ℂ
      ((H.rationalizedCohomologyEquiv n).baseChange (CanonicalRationalization.Carrier R) ℂ _ _ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z y =>
    change z ⊗ₜ[CanonicalRationalization.Carrier R]
      G.rationalizedCohomologyEquiv n
        ((HomologicalComplex.homologyMap f.source n).hom.baseChange
          (CanonicalRationalization.Carrier R) y) =
      z ⊗ₜ[CanonicalRationalization.Carrier R]
        f.rationalized.cohomologyLinear n (H.rationalizedCohomologyEquiv n y)
    rw [f.rationalizedCohomologyEquiv_naturality n y]

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom