import CodexAIGCGodementFlatFieldInjectives
import CodexAIGCContinuousRealFieldStructure
import CodexAIGCContinuousFunctionsOpenPullback
import CodexAIGCOpenInjectiveResolutionCohomology
import CodexAIGCGodementOpenCohomologyDegreeOne
import CodexAIGCContinuousRealAcyclic
import CodexAIGCPetersSteenbrinkCh04Sec01SmoothStatements
import Mathlib.Topology.Compactness.SigmaCompact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff

namespace CodexAIGC.RealGodementDirectImageVanishing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeGodement
  MixedHodge.PetersSteenbrink.Ch04

private abbrev coeff (S : TopCat) := ContinuousFunctionsModule.sheaf S ℝ

private theorem term (S : TopCat) (i : ℤ) :
    Injective ((nativeGodementObjectBoundedComplex ℤ S (coeff S)).obj.X i) := by
  let C := (resolutionFunctor ℤ S).obj (coeff S)
  let E := nativeGodementObjectBoundedComplex ℤ S (coeff S)
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    apply Injective.of_iso (C.extendXIso ComplexShape.embeddingUpNat rfl).symm
    have hf : (algebraMap ℤ ℝ).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
    exact GodementFlatFieldInjectives.restricted_term S (algebraMap ℤ ℝ) hf
      (ContinuousRealFieldStructure.sheaf S) (coeff S)
      (ContinuousRealFieldStructure.restrictIso S) n
  · have hE : IsZero (E.obj.X i) := C.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro n hn
      change (n : ℤ) = i at hn
      omega)
    exact hE.injective

private theorem sections_epi {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (O : Opens (TopCat.of D.openComplement)) :
    Epi ((evaluationSheafFunctor ℤ (TopCat.of D.openComplement) O).map
      ((quotientProjection ℤ (TopCat.of D.openComplement)).app (coeff (TopCat.of D.openComplement)))) := by
  let S := TopCat.of D.openComplement
  let E := Coordinates X
  letI : T2Space X.space := X.hausdorff
  letI : SecondCountableTopology X.space := X.secondCountable
  letI : ChartedSpace E X.space := atlasChartedSpace X
  letI : IsManifold (𝓘(ℝ, E)) ∞ X.space := atlasRealManifold X
  letI : LocallyCompactSpace X.space := ChartedSpace.locallyCompactSpace E X.space
  letI : LocallyCompactSpace (↥D.openComplement) := D.openComplement.isOpen.locallyCompactSpace
  letI : LocallyCompactSpace (↥O) := O.isOpen.locallyCompactSpace
  let G := nativeDerivedGlobalSections ℤ (TopCat.of O) 1
  let A := coeff S
  let C := nativeGodementObjectBoundedComplex ℤ S A
  let u := nativeGodementObjectBoundedAugmentation ℤ S A
  let e := ContinuousFunctionsOpenPullback.iso (A := ℝ) (openToSpace O) O.isOpenEmbedding
  have h := ContinuousRealAcyclic.acyclic (M := O) (𝓘(ℝ, E)) 0
  have hz : IsZero (G.obj ((TopCat.Sheaf.pullback (ModuleCat ℤ) (openToSpace O)).obj A)) :=
    h.of_iso (G.mapIso e)
  have hu : QuasiIso u.hom := nativeGodementObjectBoundedAugmentation_quasiIso ℤ S A
  let a := OpenInjectiveResolutionCohomology.iso ℤ O A C u.hom hu (term S) 1
  exact Preadditive.epi_of_isZero_cokernel _
    (hz.of_iso (a ≪≫ GodementOpenCohomologyDegreeOne.iso ℤ O A).symm)

/-- Continuous real coefficients have vanishing first higher direct image
on the actual open complement of the SNC divisor. -/
theorem isZero {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    IsZero ((directImageComplex ℤ D.inclusion
      (extendNat ((resolutionFunctor ℤ (TopCat.of D.openComplement)).obj
        (coeff (TopCat.of D.openComplement))))).homology 1) := by
  let S := TopCat.of D.openComplement
  let P := TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion
  let b := P.map ((quotientProjection ℤ S).app (coeff S))
  letI : Epi b := by
    apply (TopCat.Sheaf.forget (ModuleCat ℤ) X.space).epi_of_epi_map
    apply (NatTrans.epi_iff_epi_app _).2
    intro V
    exact sections_epi D (Opens.comap D.inclusion.hom V.unop)
  exact (isZero_cokernel_of_epi b).of_iso
    (GodementDirectImageDegreeOne.iso ℤ D.inclusion (coeff S))

#print axioms isZero

end CodexAIGC.RealGodementDirectImageVanishing
