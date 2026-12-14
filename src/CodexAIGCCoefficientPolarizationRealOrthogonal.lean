import CodexAIGCCoefficientHermitianRealification
import CodexAIGCBilinearOrthogonalTransport
noncomputable section
namespace CodexAIGC.MixedHodge.CoefficientPolarization
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

theorem hodge_comap_realification (H : CoefficientHodgeStructure R V) (p : ℤ) :
    (H.hodge.step p).comap CoefficientRealification.complexEquiv.toLinearMap =
      H.realHodge.hodge.step p := by
  ext x
  change CoefficientRealification.complexEquiv.symm
    (CoefficientRealification.complexEquiv x) ∈ H.realHodge.hodge.step p ↔ _
  rw [LinearEquiv.symm_apply_apply]

theorem realified_hodge_orthogonal {H : CoefficientHodgeStructure R V} {k : ℤ}
    {hk : H.IsWeight k} (P : CoefficientPolarization H k hk) (p : ℤ) :
    (H.realHodge.hodge.step p).orthogonalBilin ((P.form.baseChange ℝ).baseChange ℂ) =
      H.realHodge.hodge.step (k-p+1) := by
  rw [← hodge_comap_realification H p]
  rw [BilinearOrthogonalTransport.orthogonal_comap
    CoefficientRealification.complexEquiv ((P.form.baseChange ℝ).baseChange ℂ)
    (P.form.baseChange ℂ) (CoefficientBilinearRealification.baseChange_trans P.form)]
  rw [P.hodge_orthogonal,hodge_comap_realification]
end CodexAIGC.MixedHodge.CoefficientPolarization