import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCCokernelMapToSingle
import CodexAIGCCanonicalTruncationComparison
import CodexAIGCNativeComplexDerivedGlobalSectionsLowerBound

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.CanonicalGradedLowerBound
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.NativeSheafCoefficients

def singleDegreePlus (R : Type) [CommRing R] (T : TopCat)
    (A : ModuleSheaf R T) (q : ℤ) : CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨(HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) q).obj A,
    ⟨q, inferInstance⟩⟩

def canonicalStepPlus (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q : ℤ) :=
  subcomplexPlus C ((canonicalFiltered C).weight.step q)

theorem exists_canonicalStepCycles (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q : ℤ) :
    ∃! u : (canonicalStepPlus R T C q).obj.X q ⟶ C.obj.cycles q,
      u ≫ C.obj.iCycles q =
        (((canonicalFiltered C).weight.step q).arrow).f q := by
  let K := (canonicalFiltered C).weight.step q
  have hK : imageSubobject (K.arrow.f q) = kernelSubobject (C.obj.d q (q+1)) := by
    have he : K = canonicalSubcomplex C.obj q :=
      Classical.choose_spec (exists_canonicalWeight C.obj) q
    rw [he]
    exact (Classical.choose_spec (exists_canonicalSubcomplex C.obj q) q).2.1 rfl
  have hf : (kernelSubobject (C.obj.d q (q+1))).Factors (K.arrow.f q) := by
    rw [← hK, imageSubobject_mono]
    exact Subobject.mk_factors_self _
  have hz := (kernelSubobject_factors_iff (C.obj.d q (q+1)) (K.arrow.f q)).1 hf
  have hn : (ComplexShape.up ℤ).next q = q+1 := by simp
  refine ⟨C.obj.liftCycles (K.arrow.f q) (q+1) hn hz,
    C.obj.liftCycles_i (K.arrow.f q) (q+1) hn hz, ?_⟩
  intro v hv
  apply (cancel_mono (C.obj.iCycles q)).1
  exact hv.trans (C.obj.liftCycles_i (K.arrow.f q) (q+1) hn hz).symm

def canonicalStepCycles (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q : ℤ) :=
  Classical.choose (exists_canonicalStepCycles R T C q)

theorem exists_canonicalStepToSingle (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q : ℤ) :
    ∃! u : canonicalStepPlus R T C q ⟶ singleDegreePlus R T (C.obj.homology q) q,
      u.hom.f q =
        canonicalStepCycles R T C q ≫ C.obj.homologyπ q ≫
          (singleObjXSelf (.up ℤ) q (C.obj.homology q)).inv := by
  let K : CochainComplex (ModuleSheaf R T) ℤ := (canonicalStepPlus R T C q).obj
  let t := canonicalStepCycles R T C q
  have ht : t ≫ C.obj.iCycles q =
      (((canonicalFiltered C).weight.step q).arrow).f q :=
    (Classical.choose_spec (exists_canonicalStepCycles R T C q)).1
  have hd (i : ℤ) (_hi : (ComplexShape.up ℤ).Rel i q) :
      K.d i q ≫ (t ≫ C.obj.homologyπ q) = 0 := by
    have he : K.d i q ≫ t =
        (((canonicalFiltered C).weight.step q).arrow).f i ≫ C.obj.toCycles i q := by
      apply (cancel_mono (C.obj.iCycles q)).1
      rw [Category.assoc, ht, Category.assoc, C.obj.toCycles_i]
      exact (((canonicalFiltered C).weight.step q).arrow.comm i q).symm
    rw [← Category.assoc, he, Category.assoc, C.obj.toCycles_comp_homologyπ, comp_zero]
  let f : canonicalStepPlus R T C q ⟶ singleDegreePlus R T (C.obj.homology q) q :=
    ⟨HomologicalComplex.mkHomToSingle (t ≫ C.obj.homologyπ q) hd⟩
  have hf : f.hom.f q = t ≫ C.obj.homologyπ q ≫
      (singleObjXSelf (.up ℤ) q (C.obj.homology q)).inv :=
    HomologicalComplex.mkHomToSingle_f (t ≫ C.obj.homologyπ q) hd
  refine ⟨f, hf, ?_⟩
  intro g hg
  apply ObjectProperty.hom_ext
  exact HomologicalComplex.to_single_hom_ext (hg.trans hf.symm)

def canonicalStepToSingle (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q : ℤ) :=
  Classical.choose (exists_canonicalStepToSingle R T C q)

theorem exists_canonicalGradedToSingle (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q : ℤ) :
    ∃! u : weightedGradedPlus (canonicalFiltered C) q ⟶
      singleDegreePlus R T (C.obj.homology q) q,
      (⟨(canonicalFiltered C).weight.gradedProjection q⟩ :
        canonicalStepPlus R T C q ⟶ weightedGradedPlus (canonicalFiltered C) q) ≫ u =
          canonicalStepToSingle R T C q := by
  let W := (canonicalFiltered C).weight
  let f := (canonicalStepToSingle R T C q).hom
  have hK : IsZero ((W.step (q-1) : Complex R T).X q) := by
    have he : W.step (q-1) = canonicalSubcomplex C.obj (q-1) :=
      Classical.choose_spec (exists_canonicalWeight C.obj) (q-1)
    rw [he]
    exact (Classical.choose_spec (exists_canonicalSubcomplex C.obj (q-1)) q).2.2 (by omega)
  let h := CodexAIGC.CokernelMapToSingle.exists_map
    (W.gradedInclusion q) (C.obj.homology q) q f hK
  let g : weightedGradedPlus (canonicalFiltered C) q ⟶
      singleDegreePlus R T (C.obj.homology q) q :=
    ⟨Classical.choose h⟩
  have hg : (⟨W.gradedProjection q⟩ : canonicalStepPlus R T C q ⟶
      weightedGradedPlus (canonicalFiltered C) q) ≫ g = canonicalStepToSingle R T C q := by
    apply ObjectProperty.hom_ext
    exact (Classical.choose_spec h).1
  refine ⟨g, hg, ?_⟩
  intro v hv
  apply ObjectProperty.hom_ext
  exact (Classical.choose_spec h).2 v.hom (congrArg (fun t => t.hom) hv)

def canonicalGradedToSingle (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q : ℤ) :=
  Classical.choose (exists_canonicalGradedToSingle R T C q)

theorem canonicalGradedToSingle_quasiIso (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q : ℤ) :
    QuasiIso (canonicalGradedToSingle R T C q).hom := by
  have h (a : ℤ) : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      C.obj a ((canonicalFiltered C).weight.step a) := by
    have he : (canonicalFiltered C).weight.step a = canonicalSubcomplex C.obj a :=
      Classical.choose_spec (exists_canonicalWeight C.obj) a
    exact he.symm ▸ (Classical.choose_spec (exists_canonicalSubcomplex C.obj a))
  let W := (canonicalFiltered C).weight
  exact CodexAIGC.CanonicalTruncationComparison.canonical_graded_to_single_quasiIso
    C.obj q (W.step (q-1)) (W.step q) (h (q-1)) (h q) (W.monotone (by omega))
    (canonicalStepCycles R T C q)
    (Classical.choose_spec (exists_canonicalStepCycles R T C q)).1
    (canonicalStepToSingle R T C q).hom
    (Classical.choose_spec (exists_canonicalStepToSingle R T C q)).1
    (canonicalGradedToSingle R T C q).hom
    (congrArg (fun v => v.hom) (Classical.choose_spec (exists_canonicalGradedToSingle R T C q)).1)

theorem canonicalGradedToSingle_hyperIso (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q m : ℤ) :
    IsIso ((hypercohomologyComparisonFunctor T R m).map
      (canonicalGradedToSingle R T C q)) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R T)
  let a := canonicalGradedToSingle R T C q
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a
    (canonicalGradedToSingle_quasiIso R T C q)
  change IsIso ((nativeHypercohomologyFunctor R T m).map (W.Q.map a))
  infer_instance

def canonicalGradedHyperIso (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q m : ℤ) :
    hypercohomology R T (weightedGradedPlus (canonicalFiltered C) q) m ≅
      hypercohomology R T (singleDegreePlus R T (C.obj.homology q) q) m := by
  letI := canonicalGradedToSingle_hyperIso R T C q m
  exact asIso ((hypercohomologyComparisonFunctor T R m).map
    (canonicalGradedToSingle R T C q))

theorem hypercohomology_isZero (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (q k : ℤ) (hk : k < q) :
    IsZero (hypercohomology R T (weightedGradedPlus (canonicalFiltered C) q) k) := by
  let A := singleDegreePlus R T (C.obj.homology q) q
  haveI : A.obj.IsStrictlyGE q := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) q).obj
      (C.obj.homology q)) q)
  have hz : IsZero (hypercohomology R T A k) :=
    nativeHypercohomology_isZero_of_isStrictlyGE R T A q k hk
  exact hz.of_iso (canonicalGradedHyperIso R T C q k)

end CodexAIGC.CanonicalGradedLowerBound
