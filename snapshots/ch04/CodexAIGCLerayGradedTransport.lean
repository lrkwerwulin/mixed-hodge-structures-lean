import CodexAIGCPetersSteenbrinkCh04Leray

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.LerayGradedTransport
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.PetersSteenbrink.Ch04

def cohomologyIso {S T : TopCat} (f : S ⟶ T) (n : ℤ) :
    (lerayWeightedComplex f).weighted.complex.homology n ≅ ordinaryCohomology ℚ S n :=
  (nativeGodementHypercohomologyComputedIso ℚ T
    (derivedDirectImagePlus ℚ f (constantPlus ℚ S)) n).symm ≪≫
      derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) n

theorem zeroDifferentials {S T : TopCat} (f : S ⟶ T) (h : LerayDegeneratesE2 f) :
    StationarySpectralConvergence.ZeroDifferentials (lerayWeightedComplex f).weighted := by
  intro r hr a m
  have hh := h (r+1) (by omega) (m-a) a
  have he : (lerayWeightedComplex f).weighted.spectralDifferential ((r+1)-1) a ((m-a)+a) = 0 :=
    (StationarySpectralConvergence.differentialTo_zero_iff _ _ _ _ _ _ _).mp hh
  have transport (r' : ℕ) (m' : ℤ) (hr' : r' = r) (hm' : m' = m)
      (hz : (lerayWeightedComplex f).weighted.spectralDifferential r' a m'=0) :
      (lerayWeightedComplex f).weighted.spectralDifferential r a m=0 := by
    cases hr'
    cases hm'
    exact hz
  exact transport _ _ (by omega) (by omega) he

theorem weight_image {S T : TopCat} (f : S ⟶ T) (n a : ℤ) :
    (((lerayWeightedComplex f).weighted.cohomologyWeight n).step a).map
      (cohomologyIso f n).hom.hom = lerayFiltration f n (n-a) := by
  let D := derivedDirectImagePlus ℚ f (constantPlus ℚ S)
  let A := lerayFilteredDirectImage f
  let N := lerayLowerBound f
  letI : A.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
  let C := (lerayWeightedComplex f).weighted
  let eg := nativeGodementHypercohomologyComputedIso ℚ T D n
  let ed := derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) n
  let e := cohomologyIso f n
  have hc : (hypercohomologyImage D ((canonicalWeight D.obj).step a) n).map eg.hom.hom =
      (C.cohomologyWeight n).step a := GodementWeightImage.image A N n a
  calc
   _ = ((hypercohomologyImage D ((canonicalWeight D.obj).step a) n).map eg.hom.hom).map e.hom.hom :=
     congrArg (fun P => P.map e.hom.hom) hc.symm
   _ = (hypercohomologyImage D ((canonicalWeight D.obj).step a) n).map ed.hom.hom := by
     rw [← Submodule.map_comp]
     have he : e.hom.hom.comp eg.hom.hom = ed.hom.hom := by
       have he' : eg.hom ≫ e.hom=ed.hom := by
         change eg.hom ≫ eg.inv ≫ ed.hom = ed.hom
         exact eg.hom_inv_id_assoc ed.hom
       simpa only [ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom he'
     rw [he]
   _ = lerayFiltration f n (n-a) := by
     unfold lerayFiltration
     rw [show n-(n-a)=a by omega]

end CodexAIGC.LerayGradedTransport
