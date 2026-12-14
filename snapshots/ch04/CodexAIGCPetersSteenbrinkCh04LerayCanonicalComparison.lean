import CodexAIGCPetersSteenbrinkCh04Leray
import CodexAIGCGodementSpectralStepComparison
import CodexAIGCLerayGradedTransport
import CodexAIGCStationaryStepNormalization
import CodexAIGCGradedSubspaceEquivalence

/-! Canonical E_2-to-Leray-graded comparison fixed on actual truncation
hypercohomology. This normalization rules out an arbitrary vector-space
isomorphism when transporting the geometric Hodge structure to a page. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

def lerayWeightStepPlus {S T : TopCat} (f : S ⟶ T) (q : ℤ) :=
  subcomplexPlus (derivedDirectImagePlus ℚ f (constantPlus ℚ S))
    ((lerayFilteredDirectImage f).weight.step q)

def lerayStepToGrPlus {S T : TopCat} (f : S ⟶ T) (q : ℤ) :
    lerayWeightStepPlus f q ⟶ weightedGradedPlus (lerayFilteredDirectImage f) q :=
  ⟨(lerayFilteredDirectImage f).weight.gradedProjection q⟩

def lerayEOneHyperIso {S T : TopCat} (f : S ⟶ T) (q m : ℤ) :
    ModuleCat.of ℚ ((lerayWeightedComplex f).weighted.SpectralPage 1 q m) ≅
      hypercohomology ℚ T (weightedGradedPlus (lerayFilteredDirectImage f) q) m := by
  let C := lerayFilteredDirectImage f
  let n := lerayLowerBound f
  letI : C.complex.IsStrictlyGE n := Classical.choose_spec C.boundedBelow
  exact (lerayWeightedComplex f).weighted.eOneComplexHomologyIso q m ≪≫
    (homologyFunctor (ModuleCat ℚ) (.up ℤ) m).mapIso
      (C.godementSectionsWeightGradedIso n q) ≪≫
    (nativeGodementHypercohomologyComputedIso ℚ T (weightedGradedPlus C q) m).symm

def lerayStepToPage {S T : TopCat} (f : S ⟶ T) (p q : ℤ) :
    hypercohomology ℚ T (lerayWeightStepPlus f q) (p+q) →ₗ[ℚ] LerayPage f 2 p q :=
  (lerayEOneHyperIso f q (p+q)).inv.hom.comp
    ((hypercohomologyComparisonFunctor T ℚ (p+q)).map (lerayStepToGrPlus f q)).hom

def lerayStepToTotal {S T : TopCat} (f : S ⟶ T) (q m : ℤ) :
    hypercohomology ℚ T (lerayWeightStepPlus f q) m ⟶ ordinaryCohomology ℚ S m :=
  (hypercohomologyComparisonFunctor T ℚ m).map
    ⟨((lerayFilteredDirectImage f).weight.step q).arrow⟩ ≫
      (derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) m).hom

def lerayStepToSubmodule {S T : TopCat} (f : S ⟶ T) (p q : ℤ) :
    hypercohomology ℚ T (lerayWeightStepPlus f q) (p+q) →ₗ[ℚ]
      lerayFiltration f (p+q) p where
  toFun x := ⟨lerayStepToTotal f q (p+q) x, by
    change _ ∈ (hypercohomologyImage
      (derivedDirectImagePlus ℚ f (constantPlus ℚ S))
      ((lerayFilteredDirectImage f).weight.step (p+q-p)) (p+q)).map
        (derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) (p+q)).hom.hom
    have he : p+q-p=q := by omega
    rw [he]
    exact ⟨_, ⟨x, rfl⟩, rfl⟩⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    exact map_add (lerayStepToTotal f q (p+q)).hom x y
  map_smul' := by
    intro r x
    apply Subtype.ext
    exact map_smul (lerayStepToTotal f q (p+q)).hom r x

def lerayStepToGraded {S T : TopCat} (f : S ⟶ T) (p q : ℤ) :
    hypercohomology ℚ T (lerayWeightStepPlus f q) (p+q) →ₗ[ℚ]
      LerayGraded f (p+q) p :=
  (gradedClass (lerayFiltration f (p+q) p) (lerayFiltration f (p+q) (p+1))).comp
    (lerayStepToSubmodule f p q)

private theorem codex_lerayPage_eq {S T : TopCat} (f : S ⟶ T) (p q : ℤ) :
    let A := lerayFilteredDirectImage f
    let N := lerayLowerBound f
    letI : A.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
    ModuleCat.ofHom (lerayStepToPage f p q) =
      (GodementStepCohomology.iso (lerayFilteredDirectImage f) (lerayLowerBound f) q (p+q)).hom ≫
      HomologicalComplex.homologyMap (SpectralEOneCycleDictionary.projection (lerayWeightedComplex f).weighted q) (p+q) ≫
      ((lerayWeightedComplex f).weighted.eOneComplexHomologyIso q (p+q)).inv := by
  dsimp only
  let A := lerayFilteredDirectImage f
  let N := lerayLowerBound f
  letI : A.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
  have hp := GodementSpectralStepComparison.projection_to_page A N q (p+q)
  simpa only [GodementSpectralStepComparison.eOne,GodementStepCohomology.toGrade,
    GodementStepCohomology.step,GodementStepCohomology.plus,lerayStepToPage,lerayEOneHyperIso,
    lerayWeightStepPlus,lerayStepToGrPlus,lerayWeightedComplex] using! hp

private theorem codex_lerayTotal_eq {S T : TopCat} (f : S ⟶ T) (q n : ℤ) :
    let A := lerayFilteredDirectImage f
    let N := lerayLowerBound f
    letI : A.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
    lerayStepToTotal f q n = (GodementStepCohomology.iso A N q n).hom ≫
      HomologicalComplex.homologyMap ((lerayWeightedComplex f).weighted.weightInclusion q).chainMap n ≫
        (LerayGradedTransport.cohomologyIso f n).hom := by
  dsimp only
  let A := lerayFilteredDirectImage f
  let N := lerayLowerBound f
  letI : A.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
  let D := derivedDirectImagePlus ℚ f (constantPlus ℚ S)
  let eg := nativeGodementHypercohomologyComputedIso ℚ T D n
  let ed := derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) n
  have hi := GodementStepCohomology.inclusion_square A N q n
  change (hypercohomologyComparisonFunctor T ℚ n).map (GodementStepCohomology.inclusion A q) ≫ eg.hom =
    (GodementStepCohomology.iso A N q n).hom ≫
      HomologicalComplex.homologyMap ((lerayWeightedComplex f).weighted.weightInclusion q).chainMap n at hi
  have hj := congrArg (fun m => m ≫ eg.inv ≫ ed.hom) hi
  simpa only [lerayStepToTotal,GodementStepCohomology.inclusion,GodementStepCohomology.step,
    GodementStepCohomology.plus,lerayWeightStepPlus,LerayGradedTransport.cohomologyIso,
    Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc] using! hj


theorem exists_canonicalLerayGradedIso {S T : TopCat} (f : S ⟶ T)
    (h : LerayDegeneratesE2 f) (p q : ℤ) :
    ∃! e : ModuleCat.of ℚ (LerayPage f 2 p q) ≅ ModuleCat.of ℚ (LerayGraded f (p+q) p),
      e.hom.hom.comp (lerayStepToPage f p q)=lerayStepToGraded f p q := by
  let n := p+q
  let D := derivedDirectImagePlus ℚ f (constantPlus ℚ S)
  let A := lerayFilteredDirectImage f
  let N := lerayLowerBound f
  letI : A.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
  let C := (lerayWeightedComplex f).weighted
  let hd := LerayGradedTransport.zeroDifferentials f h
  let eg := nativeGodementHypercohomologyComputedIso ℚ T D n
  let ed := derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) n
  let e := LerayGradedTransport.cohomologyIso f n
  have hw (a : ℤ) : ((C.cohomologyWeight n).step a).map e.hom.hom =
      lerayFiltration f n (n-a) := LerayGradedTransport.weight_image f n a
  have hp : ((C.cohomologyWeight n).step q).map e.toLinearEquiv.toLinearMap =
      lerayFiltration f n p := by
    simpa only [CategoryTheory.Iso.toLinearMap_toLinearEquiv,n,show p+q-q=p by omega] using! hw q
  have hq : ((C.cohomologyWeight n).step (q-1)).map e.toLinearEquiv.toLinearMap =
      lerayFiltration f n (p+1) := by
    simpa only [CategoryTheory.Iso.toLinearMap_toLinearEquiv,n,show p+q-(q-1)=p+1 by omega] using! hw (q-1)
  let g := GradedSubspaceEquivalence.equiv e.toLinearEquiv
    ((C.cohomologyWeight n).step q) ((C.cohomologyWeight n).step (q-1))
    (lerayFiltration f n p) (lerayFiltration f n (p+1)) hp hq
  let E := (StationarySpectralConvergence.oneToGraded hd q n).toModuleIso ≪≫ g.toModuleIso
  let es := GodementStepCohomology.iso A N q n
  have hpage : ModuleCat.ofHom (lerayStepToPage f p q) = es.hom ≫
      HomologicalComplex.homologyMap (SpectralEOneCycleDictionary.projection C q) n ≫
      (C.eOneComplexHomologyIso q n).inv := by
    exact codex_lerayPage_eq f p q
  have htotal : lerayStepToTotal f q n = es.hom ≫
      HomologicalComplex.homologyMap (C.weightInclusion q).chainMap n ≫ e.hom := by
    exact codex_lerayTotal_eq f q n
  have hs : Function.Surjective (lerayStepToPage f p q) := by
    intro y
    obtain ⟨z,hz⟩ := SpectralStepClasses.page_surjective C hd q n y
    refine ⟨es.inv z,?_⟩
    have hx := congrArg (fun m => m.hom (es.inv z)) hpage
    change lerayStepToPage f p q (es.inv z) = StationaryStepNormalization.toPage C q n (es.hom (es.inv z)) at hx
    change StationaryStepNormalization.toPage C q n z = y at hz
    exact hx.trans ((congrArg (StationaryStepNormalization.toPage C q n) (es.inv_hom_id_apply z)).trans hz)
  have hnorm : E.hom.hom.comp (lerayStepToPage f p q) = lerayStepToGraded f p q := by
    apply LinearMap.ext
    intro x
    have hpx : lerayStepToPage f p q x = StationaryStepNormalization.toPage C q n (es.hom x) := by
      exact congrArg (fun m => m.hom x) hpage
    change g (StationarySpectralConvergence.oneToGraded hd q n (lerayStepToPage f p q x)) =
      gradedClass (lerayFiltration f n p) (lerayFiltration f n (p+1)) (lerayStepToSubmodule f p q x)
    calc
     _ = g (StationarySpectralConvergence.oneToGraded hd q n (StationaryStepNormalization.toPage C q n (es.hom x))) :=
       congrArg (fun z => g (StationarySpectralConvergence.oneToGraded hd q n z)) hpx
     _ = g (gradedClass ((C.cohomologyWeight n).step q) ((C.cohomologyWeight n).step (q-1))
         (StationaryStepNormalization.toStep C q n (es.hom x))) :=
       congrArg g (LinearMap.congr_fun (StationaryStepNormalization.normalized C hd q n) (es.hom x))
     _ = gradedClass (lerayFiltration f n p) (lerayFiltration f n (p+1))
         ⟨e.toLinearEquiv (StationaryStepNormalization.toStep C q n (es.hom x)).val,
          GradedSubspaceEquivalence.preserves e.toLinearEquiv _ _ hp _
            (StationaryStepNormalization.toStep C q n (es.hom x)).property⟩ :=
       GradedSubspaceEquivalence.equiv_class e.toLinearEquiv _ _ _ _ hp hq
         (StationaryStepNormalization.toStep C q n (es.hom x))
     _ = _ := by
       apply congrArg (gradedClass (lerayFiltration f n p) (lerayFiltration f n (p+1)))
       apply Subtype.ext
       exact (congrArg (fun m => m.hom x) htotal).symm
  refine ⟨E,hnorm,?_⟩
  intro E' hE'
  apply CategoryTheory.Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact (LinearMap.congr_fun hE' x).trans (LinearMap.congr_fun hnorm x).symm

def canonicalLerayGradedIso {S T : TopCat} (f : S ⟶ T)
    (h : LerayDegeneratesE2 f) (p q : ℤ) :=
  Classical.choose (exists_canonicalLerayGradedIso f h p q)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
