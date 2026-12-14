import CodexAIGCPetersSteenbrinkCh02DeRhamFiltration
import CodexAIGCBifilteredHomologyMaps
import CodexAIGCGenericSpectralSequence
import CodexAIGCRealPureHodge

/-! Proposition 2.27 on the actual filtered de Rham hypercohomology.
The comparison out of Dolbeault cohomology is normalized by the two maps
out of the hypercohomology of the truncation, before taking its quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits
open Ch04 NativeModuleSheaves NativeSheafFilteredComplexData

/-- Degeneration is vanishing of all positive-page differentials in the
spectral sequence of the filtered Godement global-sections complex. -/
def DeRhamDegeneratesAtEOne (X : AnalyticManifold) : Prop :=
  let C := (filteredHolomorphicDeRham X).godementNative.toBifiltered.filtrationAsWeight
  ∀ r : ℕ, 1 ≤ r → ∀ p k : ℤ, C.spectralDifferential r (-p) k = 0

private abbrev truncationPlus (X : AnalyticManifold) (p : ℤ) :=
  boundedHodgeStep (filteredHolomorphicDeRham X).source (filteredHolomorphicDeRham X).hodge p

private abbrev hodgeTruncationInclusion (X : AnalyticManifold) (p : ℤ) :=
  hodgeInclusion (filteredHolomorphicDeRham X).source (filteredHolomorphicDeRham X).hodge p

/-- The sheaf of holomorphic p-forms viewed as a complex in degree p. -/
def holomorphicFormsAtDegree (X : AnalyticManifold) (p : ℕ) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨(HomologicalComplex.single (ModuleSheaf ℂ X.space) (.up ℤ) (p : ℤ)).obj
    (holomorphicFormSheaf X p), ⟨p, by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i hi
      exact HomologicalComplex.isZero_single_obj_X (.up ℤ) (p : ℤ)
        (holomorphicFormSheaf X p) i (by omega)⟩⟩

/-- Sheaf cohomology of holomorphic p-forms in degree q, computed using
the singleton complex in degree p and total cohomological degree p+q. -/
abbrev DolbeaultCohomology (X : AnalyticManifold) (p : ℕ) (q : ℤ) :=
  hypercohomology ℂ X.space (holomorphicFormsAtDegree X p) ((p : ℤ)+q)

/-- The truncation at p projects to its degree p term. Its degree p map
is induced by the actual inclusion into the full holomorphic complex. -/
def truncationToHolomorphicForms (X : AnalyticManifold) (p : ℕ) :
    truncationPlus X p ⟶ holomorphicFormsAtDegree X p :=
  ObjectProperty.homMk (HomologicalComplex.mkHomToSingle
    ((deRhamTruncation X p).arrow.f p ≫
      ((holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)).hom) (by
      intro i hi
      apply IsZero.eq_of_src
      apply (Classical.choose_spec
        (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
          (holomorphicDeRham X) (p : ℤ)) i).2
      change i + 1 = (p : ℤ) at hi
      omega))

/-- The genuine quotient of successive steps of the image filtration. -/
abbrev DeRhamHodgeGrade (X : AnalyticManifold) (k p : ℤ) :=
  let F := putativeHodgeFiltration X k
  (F.step p) ⧸ (F.step (p+1)).comap (F.step p).subtype

/-- Truncation hypercohomology maps onto the associated grade by its
actual map into ambient hypercohomology, followed by range and quotient. -/
def truncationToCohomologyGrade (X : AnalyticManifold) (k p : ℤ) :
    hypercohomology ℂ X.space (truncationPlus X p) k →ₗ[ℂ] DeRhamHodgeGrade X k p :=
  let F := putativeHodgeFiltration X k
  let H := (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q ⋙
    nativeHypercohomologyFunctor ℂ X.space k
  ((F.step (p+1)).comap (F.step p).subtype).mkQ.comp
    (H.map (hodgeTruncationInclusion X p)).hom.rangeRestrict

/-- First part of Proposition 2.27. The canonical identification sends
the Dolbeault image of every truncated class to its class modulo F^{p+1}. -/
theorem proposition_2_27_graded (X : AnalyticManifold) [CompactSpace X.space]
    (h : DeRhamDegeneratesAtEOne X) (p : ℕ) (q : ℤ) :
    let k := (p : ℤ)+q
    let H := (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q ⋙
      nativeHypercohomologyFunctor ℂ X.space k
    ∃ e : DolbeaultCohomology X p q ≃ₗ[ℂ] DeRhamHodgeGrade X k p,
      Function.Surjective (H.map (truncationToHolomorphicForms X p)).hom ∧
      e.toLinearMap.comp (H.map (truncationToHolomorphicForms X p)).hom =
        truncationToCohomologyGrade X k p := by
  sorry

/-- The Betti-number equality in Proposition 2.27. Only p from 0 through
the complex dimension occurs in the sum. -/
theorem proposition_2_27_bettiNumber (X : AnalyticManifold) [CompactSpace X.space]
    (h : DeRhamDegeneratesAtEOne X) (k : ℤ) :
    let H := hypercohomology ℂ X.space (holomorphicDeRhamPlus X) k
    FiniteDimensional ℂ H ∧
      (∀ p : ℕ, FiniteDimensional ℂ (DolbeaultCohomology X p (k-(p : ℤ)))) ∧
      Module.finrank ℂ H = ∑ p ∈ Finset.range (X.dimension + 1),
        Module.finrank ℂ (DolbeaultCohomology X p (k-(p : ℤ))) := by
  sorry

/-- The two transversality conditions in Proposition 2.27 give opposite
filtrations in the two complementary degrees. -/
theorem proposition_2_27_pure (X : AnalyticManifold) [CompactSpace X.space]
    (h : DeRhamDegeneratesAtEOne X) (k : ℤ)
    (e : RealDeRhamComparison X k) (e' : RealDeRhamComparison X (2*(X.dimension : ℤ)-k))
    (t : IsPutativeHodgeTransverse X k e)
    (t' : IsPutativeHodgeTransverse X (2*(X.dimension : ℤ)-k) e') :
    IsRealPure (V := ordinaryCohomology ℝ X.space k) k (bettiPutativeHodgeFiltration X k e) ∧
    IsRealPure (V := ordinaryCohomology ℝ X.space (2*(X.dimension : ℤ)-k))
      (2*(X.dimension : ℤ)-k) (bettiPutativeHodgeFiltration X (2*(X.dimension : ℤ)-k) e') := by
  sorry

/-- The natural map from the putative Hodge summand to its filtration quotient. -/
def componentToCohomologyGrade (X : AnalyticManifold) (p q : ℤ)
    (e : RealDeRhamComparison X (p+q)) :
    putativeHodgeSubspace X p q e →ₗ[ℂ] DeRhamHodgeGrade X (p+q) p := by
  let F := putativeHodgeFiltration X (p+q)
  let B := bettiPutativeHodgeFiltration X (p+q) e
  have hs : putativeHodgeSubspace X p q e ≤ F.step p := by
    change (B.step p ⊓ RealComplexification.conjSubmodule (B.step q)).map e.toLinearMap ≤ F.step p
    exact (Submodule.map_mono inf_le_left).trans
      (Submodule.map_comap_le e.toLinearMap (F.step p))
  exact ((F.step (p+1)).comap (F.step p).subtype).mkQ.comp (Submodule.inclusion hs)

/-- Final identification in Proposition 2.27, once the real filtration
is shown to be opposite in its degree. The maps are the named comparison
through the Dolbeault and Hodge filtration quotients. -/
theorem proposition_2_27_component (X : AnalyticManifold) [CompactSpace X.space]
    (h : DeRhamDegeneratesAtEOne X) (p : ℕ) (q : ℤ)
    (e : RealDeRhamComparison X ((p : ℤ)+q))
    (hp : IsRealPure (V := ordinaryCohomology ℝ X.space ((p : ℤ)+q)) ((p : ℤ)+q)
      (bettiPutativeHodgeFiltration X ((p : ℤ)+q) e)) :
    let k := (p : ℤ)+q
    let H := (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q ⋙
      nativeHypercohomologyFunctor ℂ X.space k
    ∃ b : DolbeaultCohomology X p q ≃ₗ[ℂ] putativeHodgeSubspace X p q e,
      ((componentToCohomologyGrade X p q e).comp b.toLinearMap).comp
          (H.map (truncationToHolomorphicForms X p)).hom = truncationToCohomologyGrade X k p := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
