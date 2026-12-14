import CodexAIGCPetersSteenbrinkCh02Statements
import CodexAIGCGenericSpectralMaps

/-! The finite-dimensional degeneration argument in 2.22 and the
page-injectivity argument used in 2.29 and 2.43. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02.Dimensions
open CategoryTheory Ch04 NativeSheafFilteredComplexData
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

theorem p2_22_dimension_degeneration {K : Type} [Field K]
    (C : WeightedCochainComplex K) (S : ℤ → Finset ℤ)
    (hf : ∀ r : ℕ, 1 ≤ r → ∀ a n, FiniteDimensional K (C.SpectralPage r a n))
    (hS : ∀ a n, a ∉ S n → Subsingleton (C.SpectralPage 1 a n))
    (hh : ∀ n, FiniteDimensional K (C.complex.homology n))
    (hdim : ∀ n, Module.finrank K (C.complex.homology n) =
      ∑ a ∈ S n, Module.finrank K (C.SpectralPage 1 a n)) :
    ∀ r : ℕ, 1 ≤ r → ∀ a n, C.spectralDifferential r a n = 0 := by sorry

def deRhamWeighted (X : AnalyticManifold) : WeightedCochainComplex ℂ :=
  (filteredHolomorphicDeRham X).godementNative.toBifiltered.filtrationAsWeight

theorem p2_22_E1_dolbeault (X : AnalyticManifold) (p : ℕ) (n : ℤ) :
    Nonempty ((deRhamWeighted X).SpectralPage 1 (-(p : ℤ)) n ≃ₗ[ℂ]
      DolbeaultCohomology X p (n-(p : ℤ))) := by sorry

theorem p2_22_E1_support (X : AnalyticManifold) (a n : ℤ)
    (ha : a ∉ (Finset.range (X.dimension+1)).image (fun p : ℕ => -(p : ℤ))) :
    Subsingleton ((deRhamWeighted X).SpectralPage 1 a n) := by sorry

theorem p2_22_dimension_identity (X : AnalyticManifold) [CompactSpace X.space]
    (ω : KahlerForm X) (n : ℤ) :
    Module.finrank ℂ (ordinaryCohomology ℂ X.space n) =
      ∑ p ∈ Finset.range (X.dimension+1),
        Module.finrank ℂ (DolbeaultCohomology X p (n-(p : ℤ))) := by sorry

theorem p2_22_page_finite (X : AnalyticManifold) [CompactSpace X.space]
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    FiniteDimensional ℂ ((deRhamWeighted X).SpectralPage r a n) := by sorry

theorem p2_29_page_injective {K : Type} [Field K] {C D : WeightedCochainComplex K}
    (f : WeightedCochainComplex.Map C D)
    (h1 : ∀ a n, Function.Injective (f.spectralMap 1 a n))
    (hD : ∀ r : ℕ, 1 ≤ r → ∀ a n, D.spectralDifferential r a n = 0) :
    ∀ r : ℕ, 1 ≤ r → ∀ a n,
      C.spectralDifferential r a n = 0 ∧ Function.Injective (f.spectralMap r a n) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02.Dimensions
