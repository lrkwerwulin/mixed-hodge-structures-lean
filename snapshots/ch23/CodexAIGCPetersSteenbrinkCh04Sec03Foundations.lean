import CodexAIGCPetersSteenbrinkCh04ScalarBetti
import CodexAIGCPetersSteenbrinkCh04LogarithmicModels
import CodexAIGCPetersSteenbrinkCh04ConstantSheafMaps
import CodexAIGCPetersSteenbrinkCh04Sec02Statements
import CodexAIGCNativeGeneralSheafMixedHodgeComplex
import CodexAIGCNativeSheafWeightedComparisonGrading
import CodexAIGCNativeRestrictionGodementResolution
import CodexAIGCCanonicalTruncationComparison
import CodexAIGCClosedSingleDegreeChainMap
import CodexAIGCScalarDirectImageComplex

/-! IV.3 prerequisites: the canonical filtration on actual complexes,
the actual Godement direct image, and canonical coefficient morphisms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

theorem exists_canonicalFilteredMap {R : Type} [CommRing R] {T : TopCat}
    {C E : CochainComplex.Plus (ModuleSheaf R T)} (g : C ⟶ E) :
    ∃! u : WeightedMap (canonicalFiltered C) (canonicalFiltered E),
      u.chainMap = g.hom := by
  have hC (m : ℤ) : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      C.obj m ((canonicalFiltered C).weight.step m) := by
    change CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      C.obj m ((canonicalWeight C.obj).step m)
    have heq : (canonicalWeight C.obj).step m = canonicalSubcomplex C.obj m :=
      Classical.choose_spec (exists_canonicalWeight C.obj) m
    exact heq.symm ▸ (show CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      C.obj m (canonicalSubcomplex C.obj m) from
      Classical.choose_spec (exists_canonicalSubcomplex C.obj m))
  have hE (m : ℤ) : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      E.obj m ((canonicalFiltered E).weight.step m) := by
    change CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      E.obj m ((canonicalWeight E.obj).step m)
    have heq : (canonicalWeight E.obj).step m = canonicalSubcomplex E.obj m :=
      Classical.choose_spec (exists_canonicalWeight E.obj) m
    exact heq.symm ▸ (show CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      E.obj m (canonicalSubcomplex E.obj m) from
      Classical.choose_spec (exists_canonicalSubcomplex E.obj m))
  have h (m : ℤ) := CodexAIGC.SubcomplexOfDegreeSubobjects.canonical_lift g.hom m
    ((canonicalFiltered C).weight.step m) ((canonicalFiltered E).weight.step m) (hC m) (hE m)
  let u : WeightedMap (canonicalFiltered C) (canonicalFiltered E) :=
    { chainMap := g.hom
      weightMap := fun m => Classical.choose (h m)
      comm := fun m => (Classical.choose_spec (h m)).1 }
  refine ⟨u, rfl, ?_⟩
  intro v hv
  apply WeightedMap.ext
  exact hv

def canonicalFilteredMap {R : Type} [CommRing R] {T : TopCat}
    {C E : CochainComplex.Plus (ModuleSheaf R T)} (g : C ⟶ E) :=
  Classical.choose (exists_canonicalFilteredMap g)

theorem canonicalFilteredMap_quasiIso {R : Type} [CommRing R] {T : TopCat}
    {C E : CochainComplex.Plus (ModuleSheaf R T)} (g : C ⟶ E) (hg : QuasiIso g.hom) :
    FilteredQuasiIso R T (canonicalFilteredMap g) := by
  let v := canonicalFilteredMap g
  have hv : v.chainMap = g.hom := (Classical.choose_spec (exists_canonicalFilteredMap g)).1
  have hC (m : ℤ) : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      C.obj m ((canonicalFiltered C).weight.step m) := by
    have heq : (canonicalFiltered C).weight.step m = canonicalSubcomplex C.obj m :=
      Classical.choose_spec (exists_canonicalWeight C.obj) m
    exact heq.symm ▸ Classical.choose_spec (exists_canonicalSubcomplex C.obj m)
  have hE (m : ℤ) : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      E.obj m ((canonicalFiltered E).weight.step m) := by
    have heq : (canonicalFiltered E).weight.step m = canonicalSubcomplex E.obj m :=
      Classical.choose_spec (exists_canonicalWeight E.obj) m
    exact heq.symm ▸ Classical.choose_spec (exists_canonicalSubcomplex E.obj m)
  have hstep (m : ℤ) : QuasiIso (v.weightMap m) := by
    apply CodexAIGC.CanonicalTruncationComparison.canonical_subcomplex_map_quasiIso
      g.hom hg m _ _ (hC m) (hE m)
    exact (v.comm m).trans (congrArg (fun f => ((canonicalFiltered C).weight.step m).arrow ≫ f) hv)
  intro q
  change QuasiIso (v.gradedMap q)
  haveI : Mono ((canonicalFiltered C).weight.gradedInclusion q) := by
    dsimp [Increasing.gradedInclusion]
    infer_instance
  haveI : Mono ((canonicalFiltered E).weight.gradedInclusion q) := by
    dsimp [Increasing.gradedInclusion]
    infer_instance
  exact CodexAIGC.CanonicalTruncationComparison.quotient_map_quasiIso
    ((canonicalFiltered C).weight.gradedInclusion q)
    ((canonicalFiltered E).weight.gradedInclusion q)
    (v.weightMap (q-1)) (v.weightMap q) (v.gradedMap q)
    (v.gradedInclusion_square q)
    (by simp [WeightedMap.gradedMap, cokernel.map])
    (hstep (q-1)) (hstep q)

/-- Canonical change of constants, fixed on every constant presheaf section. -/
def godementCoefficientNat {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :
    godementConstantNat R T ⟶
      ((restrict T f).mapHomologicalComplex (.up ℕ)).obj (godementConstantNat S T) :=
  (NativeGodement.resolutionFunctor R T).map (constantCoefficient T f) ≫
    (restrictGodementResolutionIso T f (constantSheaf S T)).inv

theorem exists_godementCoefficient {R S : Type} [CommRing R] [CommRing S]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (f : R →+* S) :
    ∃! u : godementDirectImageConstant R D ⟶
      (restrictComplex X.space f).obj (godementDirectImageConstant S D),
      ∀ (q : ℕ) (V : Opens X.space),
        (((godementTermIso R D q).inv ≫ u.f q ≫
          (restrict X.space f).map (godementTermIso S D q).hom).hom.app (op V)) =
          ((godementCoefficientNat (TopCat.of D.openComplement) f).f q).hom.app
            (op (Opens.comap D.inclusion.hom V)) := by
  let O := TopCat.of D.openComplement
  let G := restrict O f
  letI : G.Additive := restrict_additive O f
  letI : G.PreservesZeroMorphisms := by infer_instance
  let K := godementConstantNat R O
  let L := godementConstantNat S O
  let a := godementCoefficientNat O f
  let w : K.extend ComplexShape.embeddingUpNat ⟶
      (restrictComplex O f).obj (L.extend ComplexShape.embeddingUpNat) :=
    CodexAIGC.ExtendToFunctorMap.map G L ComplexShape.embeddingUpNat a
  let e := CodexAIGC.ScalarDirectImageComplex.iso f D.inclusion (L.extend ComplexShape.embeddingUpNat)
  let u : godementDirectImageConstant R D ⟶
      (restrictComplex X.space f).obj (godementDirectImageConstant S D) :=
    directImageComplexMap R D.inclusion w ≫ e.hom
  have hg (q : ℕ) (V : Opens X.space) :
      (((godementTermIso R D q).inv ≫ u.f q ≫
        (restrict X.space f).map (godementTermIso S D q).hom).hom.app (op V)) =
      ((godementCoefficientNat O f).f q).hom.app (op (Opens.comap D.inclusion.hom V)) := by
    let H : ModuleSheaf R O ⥤ ModuleSheaf R X.space :=
      TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion
    have hn := CodexAIGC.ScalarDirectImageComplex.extension_normalized G K L
      ComplexShape.embeddingUpNat a q
    change (K.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).inv ≫ w.f q ≫
      G.map (L.extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).hom = a.f q at hn
    have hm := congrArg (fun z => H.map z) hn
    simp only [CategoryTheory.Functor.map_comp] at hm
    have hv := NatTrans.congr_app (congrArg (fun z => z.hom) hm) (op V)
    simp only [u,e,HomologicalComplex.comp_f,
      CodexAIGC.ScalarDirectImageComplex.iso_hom_f,Category.comp_id]
    change ((H.map (K.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).inv ≫
      H.map (w.f q) ≫ H.map (G.map (L.extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).hom)).hom.app (op V)) = _
    exact hv
  refine ⟨u,hg,?_⟩
  intro v hv
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : 0 ≤ n
  · have hq : v.f (n.toNat : ℤ) = u.f (n.toNat : ℤ) := by
      apply (cancel_epi (godementTermIso R D n.toNat).inv).mp
      apply (cancel_mono ((restrict X.space f).map (godementTermIso S D n.toNat).hom)).mp
      simp only [Category.assoc]
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext V
      exact (hv n.toNat V.unop).trans (hg n.toNat V.unop).symm
    have he : (n.toNat : ℤ) = n := by omega
    exact Eq.mp (congrArg (fun k : ℤ => v.f k = u.f k) he) hq
  · let H : ModuleSheaf R O ⥤ ModuleSheaf R X.space :=
      TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion
    letI : H.IsRightAdjoint :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) D.inclusion).isRightAdjoint
    have hz : IsZero ((godementDirectImageConstant R D).X n) :=
      H.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat n (by
        intro q hq
        change (q : ℤ) = n at hq
        omega))
    exact hz.eq_of_src _ _

def godementCoefficient {R S : Type} [CommRing R] [CommRing S]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (f : R →+* S) :=
  Classical.choose (exists_godementCoefficient D f)

/-- The literal existing integer-subring presentation. This expression is
definitionally the one in RawIntegerTensorDiagnostic.integerRealSubring.
Its small coefficient proofs are extracted from that unbuilt diagnostic module;
the unrelated infinite-cochain counterexample is not imported. -/
abbrev IntegerCoefficients : Subring ℝ := (Int.castRingHom ℝ).range

def integerRingEquiv : ℤ ≃+* IntegerCoefficients :=
  RingEquiv.ofBijective (Int.castRingHom ℝ).rangeRestrict
    ⟨by intro a b h
        exact Int.cast_injective (congrArg (fun x : IntegerCoefficients => (x : ℝ)) h),
      (Int.castRingHom ℝ).rangeRestrict_surjective⟩

instance integerNoetherian : IsNoetherianRing IntegerCoefficients :=
  isNoetherianRing_of_ringEquiv ℤ integerRingEquiv

def integerIntAlgEquiv : IntegerCoefficients ≃ₐ[ℤ] ℤ :=
  { integerRingEquiv.symm with
    commutes' := by intro z; exact map_intCast integerRingEquiv.symm z }

abbrev RationalCoefficients := CanonicalRationalization.Carrier IntegerCoefficients

def rationalIdentificationAlg : RationalCoefficients ≃ₐ[ℤ] ℚ :=
  (Algebra.TensorProduct.congr integerIntAlgEquiv ({ toRingEquiv := RingEquiv.refl ℚ, commutes' := by intro z; rfl } : ℚ ≃ₐ[ℤ] ℚ)).trans
    (Algebra.TensorProduct.lid ℤ ℚ)

instance integerRationalizationHasField : CanonicalRationalization.HasField IntegerCoefficients where
  isField := MulEquiv.isField (Field.toIsField ℚ) rationalIdentificationAlg.toRingEquiv.toMulEquiv

def rationalIdentification : RationalCoefficients ≃+* ℚ :=
  rationalIdentificationAlg.toRingEquiv

def latticeConstantSheaf (R : Subring ℝ) (T : TopCat) (w : ℤ) : ModuleSheaf R T :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj
    (ModuleCat.of R (TateComplexLattice.Carrier R w))

def latticeConstantComplex (R : Subring ℝ) (T : TopCat) (w : ℤ) :
    Complex R T :=
  (HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).obj (latticeConstantSheaf R T w)

def integralResidueTarget {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (m : ℕ) : Complex IntegerCoefficients X.space :=
  (CochainComplex.shiftFunctor (ModuleSheaf IntegerCoefficients X.space) (-(m : ℤ))).obj
    (directImageComplex IntegerCoefficients (multipleIntersectionModel D m).map
      (latticeConstantComplex IntegerCoefficients (multipleIntersectionModel D m).analytic.space
        (-(m : ℤ))))

theorem integralResidueTarget_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    ∃ n : ℤ, (integralResidueTarget D m).IsStrictlyGE n := by
  let A := multipleIntersectionModel D m
  let F : ModuleSheaf IntegerCoefficients A.analytic.space ⥤
      ModuleSheaf IntegerCoefficients X.space := TopCat.Sheaf.pushforward (ModuleCat IntegerCoefficients) A.map
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat IntegerCoefficients) A.map).isRightAdjoint
  let C := directImageComplex IntegerCoefficients A.map
    (latticeConstantComplex IntegerCoefficients A.analytic.space (-(m : ℤ)))
  letI : CochainComplex.IsStrictlyGE C 0 := by
    refine (CochainComplex.isStrictlyGE_iff C 0).2 ?_
    intro i hi
    exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      (latticeConstantSheaf IntegerCoefficients A.analytic.space (-(m : ℤ))) i (by omega))
  exact ⟨(m : ℤ), C.isStrictlyGE_shift 0 (-(m : ℤ)) m (by omega)⟩

def logCanonical {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :=
  canonicalFiltered (⟨logarithmicDeRham D, logarithmicDeRham_bounded D⟩)

theorem exists_tauToWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    ∃! u : WeightedMap (logCanonical D) (logBifiltered D).weightFrontend,
      u.chainMap = 𝟙 (logarithmicDeRham D) := by sorry

def tauToWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_tauToWeight D)

/-- Lemma 4.9(1): an actual filtered quasi-isomorphism, for every weight grade. -/
theorem lemma_4_9_1 {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    FilteredQuasiIso ℂ X.space (tauToWeight D) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
