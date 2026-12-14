import CodexAIGCLerayEdgeKernel
import CodexAIGCCanonicalTruncationHyperEpi
import CodexAIGCStationarySpectralConvergence
import CodexAIGCGodementWeightImage
import CodexAIGCGradedSubspaceEquivalence
import CodexAIGCPetersSteenbrinkCh04SheafCohomology

import CodexAIGCCanonicalGradedSheafCohomology
import CodexAIGCGodementSpectralStepComparison

/-! The genuine Leray sequence is obtained from canonical truncation of Rf_*Q.
Native page 1 is usual Leray E_2; usual d_r is native d_(r-1).
All pages, differentials and filtration subquotients are actual native objects. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

def lerayFilteredDirectImage {S T : TopCat} (f : S ⟶ T) :=
  canonicalFiltered (derivedDirectImagePlus ℚ f (constantPlus ℚ S))

def lerayLowerBound {S T : TopCat} (f : S ⟶ T) : ℤ :=
  Classical.choose (lerayFilteredDirectImage f).boundedBelow

def lerayWeightedComplex {S T : TopCat} (f : S ⟶ T) : BoundedWeightedCochain ℚ := by
  let C := lerayFilteredDirectImage f
  let n := lerayLowerBound f
  letI : C.complex.IsStrictlyGE n := Classical.choose_spec C.boundedBelow
  exact C.godementSectionsWeightedWithBound n

/-- Only r>=2 is interpreted as a usual Leray page. -/
abbrev LerayPage {S T : TopCat} (f : S ⟶ T) (r : ℕ) (p q : ℤ) :=
  (lerayWeightedComplex f).weighted.SpectralPage (r-1) q (p+q)

def lerayDifferential {S T : TopCat} (f : S ⟶ T)
    (r : ℕ) (hr : 2 ≤ r) (p q : ℤ) :
    LerayPage f r p q →ₗ[ℚ] LerayPage f r (p+(r : ℤ)) (q-(r : ℤ)+1) :=
  (lerayWeightedComplex f).weighted.spectralDifferentialTo (r-1) q (p+q)
    (q-(r : ℤ)+1) ((p+(r : ℤ))+(q-(r : ℤ)+1)) (by omega) (by omega)

def LerayDegeneratesE2 {S T : TopCat} (f : S ⟶ T) : Prop :=
  ∀ (r : ℕ) (hr : 2 ≤ r) (p q : ℤ), lerayDifferential f r hr p q=0

theorem leray_E2_sheaf_cohomology {S T : TopCat} (f : S ⟶ T) (p q : ℤ) :
    Nonempty (ModuleCat.of ℚ (LerayPage f 2 p q) ≅
      sheafCohomology ℚ (localDirectImageCohomologySheaf ℚ f q) p) := by
  let D := derivedDirectImagePlus ℚ f (constantPlus ℚ S)
  let C := lerayFilteredDirectImage f
  let N := lerayLowerBound f
  letI : C.complex.IsStrictlyGE N := Classical.choose_spec C.boundedBelow
  let e₁ : ModuleCat.of ℚ (LerayPage f 2 p q) ≅
      hypercohomology ℚ T (weightedGradedPlus C q) (p+q) :=
    GodementSpectralStepComparison.eOne C N q (p+q)
  let e₂ : hypercohomology ℚ T (weightedGradedPlus C q) (p+q) ≅
      sheafCohomology ℚ (localDirectImageCohomologySheaf ℚ f q) ((p+q)-q) :=
    CanonicalGradedSheafCohomology.iso ℚ T D q (p+q) (canonicalDirectImageCohomologyIso ℚ f q).symm
  refine ⟨e₁ ≪≫ e₂ ≪≫ eqToIso ?_⟩
  exact congrArg (fun n => sheafCohomology ℚ (localDirectImageCohomologySheaf ℚ f q) n)
    (by omega : (p+q)-q=p)


/-- L^p H^m is the image of tau_(m-p) Rf_*Q in ordinary cohomology. -/
def lerayFiltration {S T : TopCat} (f : S ⟶ T) (m p : ℤ) :
    Submodule ℚ (ordinaryCohomology ℚ S m) :=
  (hypercohomologyImage (derivedDirectImagePlus ℚ f (constantPlus ℚ S))
    ((canonicalWeight (derivedDirectImagePlus ℚ f (constantPlus ℚ S)).obj).step (m-p)) m).map
      (derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) m).hom.hom

theorem lerayFiltration_antitone {S T : TopCat} (f : S ⟶ T) (m : ℤ) :
    Antitone (lerayFiltration f m) := by
  intro p q hpq
  apply Submodule.map_mono
  let C := derivedDirectImagePlus ℚ f (constantPlus ℚ S)
  let K := (canonicalWeight C.obj).step (m-q)
  let L := (canonicalWeight C.obj).step (m-p)
  have h : K ≤ L := (canonicalWeight C.obj).monotone (by omega)
  let u : subcomplexPlus C K ⟶ subcomplexPlus C L := ⟨Subobject.ofLE K L h⟩
  have hu : u ≫ (⟨L.arrow⟩ : subcomplexPlus C L ⟶ C) =
      (⟨K.arrow⟩ : subcomplexPlus C K ⟶ C) := by
    apply ObjectProperty.hom_ext
    exact Subobject.ofLE_arrow h
  let F := hypercohomologyComparisonFunctor T ℚ m
  rintro y ⟨x, rfl⟩
  refine ⟨(F.map u).hom x, ?_⟩
  change ((F.map u ≫ F.map (⟨L.arrow⟩ : subcomplexPlus C L ⟶ C)).hom x) =
    (F.map (⟨K.arrow⟩ : subcomplexPlus C K ⟶ C)).hom x
  rw [← F.map_comp, hu]

theorem lerayFiltration_zero {S T : TopCat} (f : S ⟶ T) (m : ℤ) :
    lerayFiltration f m 0=⊤ := by
  let C := derivedDirectImagePlus ℚ f (constantPlus ℚ S)
  let g := (hypercohomologyComparisonFunctor T ℚ m).map (CanonicalTruncationHyperEpi.inclusion ℚ T C m)
  haveI : Epi g := CanonicalTruncationHyperEpi.epi ℚ T C m
  have hs := (ModuleCat.epi_iff_surjective g).mp inferInstance
  let e := derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) m
  simp only [lerayFiltration,sub_zero]
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨z,hz⟩ := e.toLinearEquiv.surjective y
  obtain ⟨x,hx⟩ := hs z
  refine ⟨z,?_,hz⟩
  change z ∈ LinearMap.range g.hom
  exact ⟨x,hx⟩

theorem lerayFiltration_kernel_edge {S T : TopCat} (f : S ⟶ T) (m : ℤ) :
    lerayFiltration f m 1=LinearMap.ker (lerayEdge ℚ f m).hom := by
  simpa only [lerayFiltration] using CodexAIGC.LerayEdgeKernel.image_eq_kernel f m

abbrev LerayGraded {S T : TopCat} (f : S ⟶ T) (m p : ℤ) :=
  GradedQuotient (lerayFiltration f m p) (lerayFiltration f m (p+1))

theorem leray_E2_associated_graded {S T : TopCat} (f : S ⟶ T)
    (h : LerayDegeneratesE2 f) (p q : ℤ) :
    Nonempty (ModuleCat.of ℚ (LerayPage f 2 p q) ≅
      ModuleCat.of ℚ (LerayGraded f (p+q) p)) := by
  let n := p+q
  let D := derivedDirectImagePlus ℚ f (constantPlus ℚ S)
  let A := lerayFilteredDirectImage f
  let N := lerayLowerBound f
  letI : A.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
  let C := (lerayWeightedComplex f).weighted
  have hd : StationarySpectralConvergence.ZeroDifferentials C := by
    intro r hr a m
    have hh := h (r+1) (by omega) (m-a) a
    have he : C.spectralDifferential ((r+1)-1) a ((m-a)+a) = 0 :=
      (StationarySpectralConvergence.differentialTo_zero_iff _ _ _ _ _ _ _).mp hh
    have transport (r' : ℕ) (m' : ℤ) (hr' : r' = r) (hm' : m' = m)
        (hz : C.spectralDifferential r' a m' = 0) : C.spectralDifferential r a m = 0 := by
      cases hr'
      cases hm'
      exact hz
    exact transport _ _ (by omega) (by omega) he
  let eg := nativeGodementHypercohomologyComputedIso ℚ T D n
  let ed := derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) n
  let e : C.complex.homology n ≅ ordinaryCohomology ℚ S n := eg.symm ≪≫ ed
  have hw (a : ℤ) : ((C.cohomologyWeight n).step a).map e.hom.hom =
      lerayFiltration f n (n-a) := by
    have hc : (hypercohomologyImage D ((canonicalWeight D.obj).step a) n).map eg.hom.hom =
        (C.cohomologyWeight n).step a := GodementWeightImage.image A N n a
    calc
     _ = ((hypercohomologyImage D ((canonicalWeight D.obj).step a) n).map eg.hom.hom).map e.hom.hom :=
       congrArg (fun P => P.map e.hom.hom) hc.symm
     _ = (hypercohomologyImage D ((canonicalWeight D.obj).step a) n).map ed.hom.hom := by
       rw [← Submodule.map_comp]
       have he : e.hom.hom.comp eg.hom.hom = ed.hom.hom := by
         have he' : eg.hom ≫ e.hom = ed.hom := by
           dsimp only [e,Iso.trans_hom,Iso.symm_hom]
           simp only [Iso.hom_inv_id_assoc]
         simpa only [ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom he'
       rw [he]
     _ = lerayFiltration f n (n-a) := by
       unfold lerayFiltration
       rw [show n-(n-a)=a by omega]
  have hp : ((C.cohomologyWeight n).step q).map e.toLinearEquiv.toLinearMap =
      lerayFiltration f n p := by
    simpa only [CategoryTheory.Iso.toLinearMap_toLinearEquiv,n,show p+q-q=p by omega] using! hw q
  have hq : ((C.cohomologyWeight n).step (q-1)).map e.toLinearEquiv.toLinearMap =
      lerayFiltration f n (p+1) := by
    simpa only [CategoryTheory.Iso.toLinearMap_toLinearEquiv,n,show p+q-(q-1)=p+1 by omega] using! hw (q-1)
  let g := GradedSubspaceEquivalence.equiv e.toLinearEquiv
    ((C.cohomologyWeight n).step q) ((C.cohomologyWeight n).step (q-1))
    (lerayFiltration f n p) (lerayFiltration f n (p+1)) hp hq
  exact ⟨(StationarySpectralConvergence.oneToGraded hd q n).toModuleIso ≪≫ g.toModuleIso⟩


end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
