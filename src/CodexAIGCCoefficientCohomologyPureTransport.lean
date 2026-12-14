import CodexAIGCFieldCoefficientHodgeComplex
import CodexAIGCLiteralTateGradedAugmentationIso
import CodexAIGCTateRealPurityTransport

/-! Generic actual cohomology-dictionary transport. Purity is transported only
through a genuine coefficient-linear source equivalence, hence through its
actual real scalar extension. The complex target dictionary handles F. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldCoefficientHodgeComplexData
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {X X' : BoundedCochain (ModuleCat K)} {Y Y' : NativeFilteredCochain ℂ}

 theorem realInducedFiltration_step_transport
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) X Y.toBounded)
    (a' : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) X' Y'.toBounded)
    (ha : a.IsAugmentedPseudoIso (complex_algebraMap_flat (K:=K)))
    (ha' : a'.IsAugmentedPseudoIso (complex_algebraMap_flat (K:=K)))
    (n k p : ℤ) (eK : X.complex.homology n ≃ₗ[K] X'.complex.homology n)
    (eC : Y.complex.homology n ≃ₗ[ℂ] Y'.complex.homology n)
    (hs : ∀ x, eC (cohomologyEquiv a ha n x) =
      cohomologyEquiv a' ha' n (eK.toLinearMap.baseChange ℂ x))
    (hF : ((Y.cohomologyFiltration n).step p).map eC.toLinearMap =
      (Y'.cohomologyFiltration n).step (p+k)) :
    (realInducedFiltration a ha n).step p =
      ((realInducedFiltration a' ha' n).step (p+k)).comap
        ((eK.toLinearMap.baseChange ℝ).baseChange ℂ) := by
  apply Submodule.ext
  intro x
  change cohomologyEquiv a ha n (CoefficientRealification.complexEquiv x) ∈
    (Y.cohomologyFiltration n).step p ↔
    cohomologyEquiv a' ha' n (CoefficientRealification.complexEquiv
      ((eK.toLinearMap.baseChange ℝ).baseChange ℂ x)) ∈
      (Y'.cohomologyFiltration n).step (p+k)
  rw [CoefficientTatePurity.realBasis_complex_naturality, ← hs]
  rw [← hF]
  constructor
  · intro hx
    exact ⟨_,hx,rfl⟩
  · rintro ⟨z,hz,he⟩
    exact eC.injective he ▸ hz

theorem realInducedFiltration_pure_transport
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) X Y.toBounded)
    (a' : SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) X' Y'.toBounded)
    (ha : a.IsAugmentedPseudoIso (complex_algebraMap_flat (K:=K)))
    (ha' : a'.IsAugmentedPseudoIso (complex_algebraMap_flat (K:=K)))
    (n k w : ℤ) (eK : X.complex.homology n ≃ₗ[K] X'.complex.homology n)
    (eC : Y.complex.homology n ≃ₗ[ℂ] Y'.complex.homology n)
    (hs : ∀ x, eC (cohomologyEquiv a ha n x) =
      cohomologyEquiv a' ha' n (eK.toLinearMap.baseChange ℂ x))
    (hF : ∀ p, ((Y.cohomologyFiltration n).step p).map eC.toLinearMap =
      (Y'.cohomologyFiltration n).step (p+k))
    (hp : IsRealPure w (realInducedFiltration a' ha' n)) :
    IsRealPure (w-2*k) (realInducedFiltration a ha n) := by
  have ht := CoefficientTatePurity.isRealPure_comap_coefficientEquiv eK
    ((realInducedFiltration a' ha' n).shift k) (w-2*k) (isRealPure_shift _ w k hp)
  intro p
  rw [realInducedFiltration_step_transport a a' ha ha' n k p eK eC hs (hF p),
    realInducedFiltration_step_transport a a' ha ha' n k (w-2*k-p+1) eK eC hs (hF _)]
  exact ht p

end CodexAIGC.MixedHodge.FieldCoefficientHodgeComplexData
