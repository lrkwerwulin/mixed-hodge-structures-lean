import CodexAIGCBoundedWeightedCochain
import CodexAIGCGenericSpectralMaps
import CodexAIGCGenericHomologyComparison
import CodexAIGCComparisonCohomology
import CodexAIGCComparisonFunctorTransport

/-! Prepared, unverified actual E1 functors and differential squares.
Filtered quasi-isomorphisms invert E1 because E1 is actual GrW cohomology;
that conclusion is proved, not supplied as a new comparison hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

private def trivialWeight (C : CochainComplex (ModuleCat K) ℤ) : WeightedCochainComplex K where
  complex := C
  weight _ := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    by_cases h : a < 0 <;> simp [IncreasingFiltration.concentrated,h]

private def trivialWeightMap {C D : CochainComplex (ModuleCat K) ℤ} (f : C ⟶ D) :
    WeightedCochainComplex.Map (trivialWeight C) (trivialWeight D) where
  chainMap := f
  weight_preserves := by
    intro i a
    by_cases h : a < 0 <;> simp [trivialWeight,IncreasingFiltration.concentrated,h]

def eOneFunctor (a n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat K where
  obj C := ModuleCat.of K (C.weighted.SpectralPage 1 a n)
  map f := ModuleCat.ofHom (f.spectralMap 1 a n)
  map_id C := by
    apply ModuleCat.hom_ext
    exact WeightedCochainComplex.Map.spectralMap_id (C:=C.weighted) 1 a n
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact WeightedCochainComplex.Map.spectralMap_comp f g 1 a n

/-- E1-to-GrW-cohomology naturality on actual quotient representatives. -/
theorem eOneHomology_naturality {C D : BoundedWeightedCochain K} (f : C ⟶ D) (a n : ℤ) :
    (eOneFunctor a n).map f ≫ (D.weighted.eOneComplexHomologyIso a n).hom =
    (C.weighted.eOneComplexHomologyIso a n).hom ≫
      HomologicalComplex.homologyMap (f.weightGradedMap a) n := by
  let g := trivialWeightMap (f.weightGradedMap a)
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.weighted.spectralCycles 1 a n)
    (C.weighted.spectralBoundaries 1 a n)).mkQ_surjective x
  have hp := LinearMap.congr_fun (g.cohomologyLinear_projection n)
    (C.weighted.cyclesOneToGradedCycles a n v)
  rw [g.cohomologyLinear_eq_homologyMap n] at hp
  exact hp.symm

theorem filteredQuasiIso_inverted_eOne (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (eOneFunctor a n) := by
  intro C D f hf
  letI : QuasiIso (f.weightGradedMap a) := hf a
  letI : IsIso (HomologicalComplex.homologyMap (f.weightGradedMap a) n) :=
    (quasiIsoAt_iff_isIso_homologyMap (f.weightGradedMap a) n).mp inferInstance
  have hi : IsIso ((eOneFunctor a n).map f ≫
      (D.weighted.eOneComplexHomologyIso a n).hom) := by
    rw [eOneHomology_naturality]
    infer_instance
  letI := hi
  exact IsIso.of_isIso_comp_right _ (D.weighted.eOneComplexHomologyIso a n).hom

/-- The actual d1 is natural for every weighted cochain map. -/
def eOneDifferential (a n : ℤ) : eOneFunctor (K:=K) a n ⟶ eOneFunctor (a-1) (n+1) where
  app C := ModuleCat.ofHom (C.weighted.spectralDifferential 1 a n)
  naturality {_ _} f := by
    apply ModuleCat.hom_ext
    exact f.spectralMap_differential 1 a n

/-- Includes every backwards arrow of the genuine comparison zigzag.
No d1 square is passed in as an assumption. -/
theorem eOneComparison_differential {C D : BoundedWeightedCochain K}
    (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C D) (a n : ℤ) :
    ModuleCat.ofHom (C.weighted.spectralDifferential 1 a n) ≫
      b.realize (eOneFunctor (a-1) (n+1)) (filteredQuasiIso_inverted_eOne (a-1) (n+1)) =
    b.realize (eOneFunctor a n) (filteredQuasiIso_inverted_eOne a n) ≫
      ModuleCat.ofHom (D.weighted.spectralDifferential 1 a n) :=
  b.realize_naturality (eOneDifferential a n)
    (filteredQuasiIso_inverted_eOne a n) (filteredQuasiIso_inverted_eOne (a-1) (n+1))
end CodexAIGC.MixedHodge.BoundedWeightedCochain
