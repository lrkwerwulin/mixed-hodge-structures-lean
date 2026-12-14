import CodexAIGCRealSubringScalarFlatness
import CodexAIGCPetersSteenbrinkCh02DerivedGlobal

/-! Definitions 2.32 and 2.33 over all Noetherian real subrings. For
pure Hodge complexes the comparison uses flat extension from R to C. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData

variable {R : Subring ℝ} [IsNoetherianRing R] {X : TopCat} {w : ℤ}

private def complexComparison {C : BoundedCochain (ModuleCat R)} {D : NativeFilteredCochain ℂ}
    (α : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) C D.toBounded)
    (hα : α.IsAugmentedPseudoIso (realSubring_complex_algebraMap_flat R)) (n : ℤ) :
    RealComplexification.Carrier (ℝ ⊗[R] C.complex.homology n) ≃ₗ[ℂ] D.complex.homology n := by
  letI := hα n
  exact CoefficientRealification.complexEquiv.trans
    ((NativeScalarExtension.tensorEquiv (S := ℂ) (C.complex.homology n)).symm.trans
      (asIso (α.augmentedCohomologyMap (realSubring_complex_algebraMap_flat R) n)).toLinearEquiv)

private def inducedPureFiltration {C : BoundedCochain (ModuleCat R)} {D : NativeFilteredCochain ℂ}
    (α : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) C D.toBounded)
    (hα : α.IsAugmentedPseudoIso (realSubring_complex_algebraMap_flat R)) (n : ℤ) :=
  (D.cohomologyFiltration n).comap (complexComparison α hα n).toLinearMap
    (complexComparison α hα n).injective

/-- The original-R complex, filtered complex over C and actual comparison
in Definition 2.32(1). Purity is on the filtration induced by that comparison. -/
structure RealSubringHodgeComplex (R : Subring ℝ) [IsNoetherianRing R] (w : ℤ) where
  source : BoundedCochain (ModuleCat R)
  native : NativeFilteredCochain ℂ
  comparison : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) source native.toBounded
  comparison_iso : comparison.IsAugmentedPseudoIso (realSubring_complex_algebraMap_flat R)
  cohomology_finite : ∀ n : ℤ, Module.Finite R (source.complex.homology n)
  differential_strict : native.DifferentialStrict
  cohomology_pure : ∀ n : ℤ, IsRealPure (w+n) (inducedPureFiltration comparison comparison_iso n)

private def sheafComplexComparison {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : SingleFilteredSheafComplex (X := X)}
    (α : SourceLinearSheafComparison X (algebraMap R ℂ) C D.source)
    (hα : ∀ n, IsIso (sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
      (realSubring_complex_algebraMap_flat R) α n)) (n : ℤ) :
    RealComplexification.Carrier (ℝ ⊗[R] ((hypercohomologyComparisonFunctor X R n).obj C)) ≃ₗ[ℂ]
      (hypercohomologyComparisonFunctor X ℂ n).obj D.source := by
  letI := hα n
  exact CoefficientRealification.complexEquiv.trans
    ((NativeScalarExtension.tensorEquiv (S := ℂ) ((hypercohomologyComparisonFunctor X R n).obj C)).symm.trans
      (asIso (sourceLinearSheafHypercohomologyMate X _ (realSubring_complex_algebraMap_flat R) α n)).toLinearEquiv)

private def inducedSheafPureFiltration {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : SingleFilteredSheafComplex (X := X)}
    (α : SourceLinearSheafComparison X (algebraMap R ℂ) C D.source)
    (hα : ∀ n, IsIso (sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
      (realSubring_complex_algebraMap_flat R) α n)) (n : ℤ) :=
  (D.hypercohomologyHodge n).comap (sheafComplexComparison α hα n).toLinearMap
    (sheafComplexComparison α hα n).injective

/-- The sheaf analogue in Definition 2.32(2). The same coefficient
comparison is used on each actual derived global group. -/
structure RealSubringSheafHodgeComplex (R : Subring ℝ) [IsNoetherianRing R] (X : TopCat) (w : ℤ) where
  source : CochainComplex.Plus (ModuleSheaf R X)
  native : SingleFilteredSheafComplex (X := X)
  comparison : SourceLinearSheafComparison X (algebraMap R ℂ) source native.source
  comparison_iso : IsIso (sourceLinearSheafAugmentedMorphism X _ (realSubring_complex_algebraMap_flat R) comparison)
  comparison_cohomology : ∀ n, IsIso (sourceLinearSheafHypercohomologyMate X _
    (realSubring_complex_algebraMap_flat R) comparison n)
  cohomology_finite : ∀ n, Module.Finite R ((hypercohomologyComparisonFunctor X R n).obj source)
  differential_strict : native.godementNative.DifferentialStrict
  cohomology_pure : ∀ n, IsRealPure (w+n) (inducedSheafPureFiltration comparison comparison_cohomology n)

/-- The Godement representative uses the same pure-complex data on the
three layers. It keeps the original comparison zigzag. -/
def realSubringGodementHodgeComplex (H : RealSubringSheafHodgeComplex R X w) :
    RealSubringHodgeComplex R w where
  source := (nativeGodementSectionsBoundedFunctor R X).obj H.source
  native := H.native.godementNative
  comparison := H.comparison.godementSections X (algebraMap R ℂ)
  comparison_iso := by sorry
  cohomology_finite n := by
    letI : Module.Finite R ((nativeHypercohomologyFunctor R X n).obj
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj H.source)) := H.cohomology_finite n
    exact Module.Finite.equiv (nativeGodementHypercohomologyComputedIso R X H.source n).toLinearEquiv
  differential_strict := H.differential_strict
  cohomology_pure := by sorry

def realSubringHodgeObject (G : RealSubringHodgeComplex R w) (n : ℤ) : CoefficientHodgeCat R := by
  letI := G.cohomology_finite n
  let P : RealPureHodgeStructure (ℝ ⊗[R] G.source.complex.homology n) (w+n) :=
    ⟨inducedPureFiltration G.comparison G.comparison_iso n, G.cohomology_pure n⟩
  exact { carrier := G.source.complex.homology n,
          finite := G.cohomology_finite n,
          hodge := { realHodge := RealHodgeStructure.ofPure P } }

def realSubringSheafHodgeObject (H : RealSubringSheafHodgeComplex R X w) (n : ℤ) : CoefficientHodgeCat R := by
  letI := H.cohomology_finite n
  let V := (hypercohomologyComparisonFunctor X R n).obj H.source
  let P : RealPureHodgeStructure (ℝ ⊗[R] V) (w+n) :=
    ⟨inducedSheafPureFiltration H.comparison H.comparison_cohomology n, H.cohomology_pure n⟩
  exact { carrier := V,
          finite := H.cohomology_finite n,
          hodge := { realHodge := RealHodgeStructure.ofPure P } }

/-- The Hodge structure on the original coefficient hypercohomology
agrees with that on the actual Godement representative under the fixed
Godement cohomology isomorphism. -/
theorem proposition_2_33_realSubring (H : RealSubringSheafHodgeComplex R X w) (n : ℤ) :
    ∃ e : realSubringSheafHodgeObject H n ≅ realSubringHodgeObject (realSubringGodementHodgeComplex H) n,
      e.hom.linear = (nativeGodementHypercohomologyComputedIso R X H.source n).hom.hom := by
  sorry

/-- Equality on every common finite support in the actual Hodge K₀. -/
theorem proposition_2_33_realSubring_euler (H : RealSubringSheafHodgeComplex R X w) (s : Finset ℤ) :
    (∑ n ∈ s, (if Even n then (1 : ℤ) else -1) •
      CoefficientPureGrothendieckGroup.objectClass R (realSubringHodgeObject (realSubringGodementHodgeComplex H) n)) =
    ∑ n ∈ s, (if Even n then (1 : ℤ) else -1) •
      CoefficientPureGrothendieckGroup.objectClass R (realSubringSheafHodgeObject H n) := by
  apply Finset.sum_congr rfl
  intro n _
  obtain ⟨e, _⟩ := proposition_2_33_realSubring H n
  rw [CoefficientPureGrothendieckGroup.objectClass_iso R e]

/-- The general real-subring triple represents the fixed derived sections
when the two derived identifications carry the same comparison. -/
structure RealSubringDerivedHodgeRepresentative (H : RealSubringSheafHodgeComplex R X w) where
  source : BoundedCochain (ModuleCat R)
  native : NativeFilteredCochain ℂ
  comparison : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) source native.toBounded
  sourceIso : (hodgeSourceQuasiIso R).Q.obj source ≅
    (hodgeSourceQuasiIso R).Q.obj (realSubringGodementHodgeComplex H).source
  nativeIso : hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted native) ≅
    hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted (realSubringGodementHodgeComplex H).native)
  comparison_square :
    realizeHodgeComplexComparison (B := native) comparison ≫
        (forgetHodgeFilteredDerivedIso R (A := native)
          (B := (realSubringGodementHodgeComplex H).native) nativeIso).hom =
      sourceIso.hom ≫ realizeHodgeComplexComparison (B := (realSubringGodementHodgeComplex H).native)
        (realSubringGodementHodgeComplex H).comparison

/-- Proposition 2.33 for each compatible representative and every
Noetherian subring of the reals. -/
theorem proposition_2_33_realSubring_representative (H : RealSubringSheafHodgeComplex R X w)
    (T : RealSubringDerivedHodgeRepresentative H) :
    ∃ G : RealSubringHodgeComplex R w,
      G.source = T.source ∧ G.native = T.native ∧ HEq G.comparison T.comparison := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
