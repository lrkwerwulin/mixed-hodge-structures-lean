import CodexAIGCLogWeightGradeConcentration
import CodexAIGCWeightTruncationComparisonOfCanonical
import CodexAIGCCanonicalToDegreeFull
import CodexAIGCStratumImmersionGeometry
import CodexAIGCPetersSteenbrinkCh04Sec02SmoothResidue
import CodexAIGCSmoothDeRhamPullback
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

theorem exists_canonicalWeight {R : Type} [CommRing R] {T : TopCat}
    (C : Complex R T) :
    ∃ W : Increasing R T C, ∀ m, W.step m = canonicalSubcomplex C m := by
  have h (m : ℤ) := Classical.choose_spec (exists_canonicalSubcomplex C m)
  let W : Increasing R T C :=
    { step := canonicalSubcomplex C
      monotone := by
        intro a b hab
        exact CodexAIGC.SubcomplexOfDegreeSubobjects.canonical_mono a b hab
          (canonicalSubcomplex C a) (canonicalSubcomplex C b) (h a) (h b)
      degree_lower := by
        intro n
        exact ⟨n-1, (h (n-1) n).2.2 (by omega)⟩
      degree_upper := by
        intro n
        exact ⟨n+1, (h (n+1) n).1 (by omega)⟩ }
  exact ⟨W, fun _ => rfl⟩

def canonicalWeight {R : Type} [CommRing R] {T : TopCat} (C : Complex R T) :
    Increasing R T C := Classical.choose (exists_canonicalWeight C)

def canonicalFiltered {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex.Plus (ModuleSheaf R T)) : BoundedFiltered R T where
  complex := C.obj
  boundedBelow := C.property
  weight := canonicalWeight C.obj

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

def constantSectionUnit (R : Type) [CommRing R] (T : TopCat) :
    (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R) ⟶ (constantSheaf R T).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app _

/-- Canonical change of constants, fixed on every constant presheaf section. -/
theorem exists_constantCoefficient {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :
    ∃! u : constantSheaf R T ⟶ (restrict T f).obj (constantSheaf S T),
      ∀ (V : Opens T) (a : R),
        (u.hom.app (op V)).hom (((constantSectionUnit R T).app (op V)).hom a) =
          (((constantSectionUnit S T).app (op V)).hom (f a)) := by
  let P : ModuleSheaf R T := (restrict T f).obj (constantSheaf S T)
  let v : (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R) ⟶ P.obj :=
    { app := fun V => ModuleCat.ofHom (X := ModuleCat.of R R) (Y := P.obj.obj V)
        { toFun := fun a => ((constantSectionUnit S T).app V).hom (f a)
          map_add' := by
            intro a b
            rw [f.map_add, map_add]
          map_smul' := by
            intro r a
            change ((constantSectionUnit S T).app V).hom (f (r*a)) =
              f r • ((constantSectionUnit S T).app V).hom (f a)
            rw [f.map_mul, ← smul_eq_mul, map_smul] }
      naturality := by
        intro V W g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact ConcreteCategory.congr_hom ((constantSectionUnit S T).naturality g) (f a) }
  let E := (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).homEquiv
    ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R)) P
  refine ⟨E.symm v, ?_, ?_⟩
  · intro V a
    have h := E.apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) a
  · intro u hu
    apply E.injective
    rw [E.apply_symm_apply]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact hu V.unop a

def constantCoefficient {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :=
  Classical.choose (exists_constantCoefficient T f)

def godementConstantNat (R : Type) [CommRing R] (T : TopCat) :
    CochainComplex (ModuleSheaf R T) ℕ :=
  (NativeGodement.resolutionFunctor R T).obj (constantSheaf R T)

def godementCoefficientNat {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :
    godementConstantNat R T ⟶
      ((restrict T f).mapHomologicalComplex (.up ℕ)).obj (godementConstantNat S T) :=
  (NativeGodement.resolutionFunctor R T).map (constantCoefficient T f) ≫
    (restrictGodementResolutionIso T f (constantSheaf S T)).inv

def godementDirectImageConstant (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : Complex R X.space :=
  directImageComplex R D.inclusion
    (extendNat (godementConstantNat R (TopCat.of D.openComplement)))

theorem godementDirectImageConstant_bounded (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (godementDirectImageConstant R D).IsStrictlyGE n := by
  refine ⟨0, (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
  intro i hi
  letI : CochainComplex.IsStrictlyGE
      (extendNat (godementConstantNat R (TopCat.of D.openComplement))) 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((godementConstantNat R (TopCat.of D.openComplement)).extend ComplexShape.embeddingUpNat) 0)
  let F : ModuleSheaf R (TopCat.of D.openComplement) ⥤ ModuleSheaf R X.space :=
    TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) D.inclusion).isRightAdjoint
  exact F.map_isZero
    ((extendNat (godementConstantNat R (TopCat.of D.openComplement))).isZero_of_isStrictlyGE
      0 i hi)

def godementDirectImagePlus (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf R X.space) :=
  ⟨godementDirectImageConstant R D, godementDirectImageConstant_bounded R D⟩

def godementTermIso (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    (godementDirectImageConstant R D).X q ≅
      (TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion).obj
        ((godementConstantNat R (TopCat.of D.openComplement)).X q) :=
  (TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion).mapIso
    ((godementConstantNat R (TopCat.of D.openComplement)).extendXIso
      ComplexShape.embeddingUpNat rfl)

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
      CodexAIGC.ScalarDirectImageComplex.iso_hom_f]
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

theorem exists_godementConstantAugmentation (R : Type) [CommRing R] (T : TopCat) :
    ∃! a : constantComplex R T ⟶ extendNat (godementConstantNat R T),
      a.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
          (NativeGodement.augmentation R T).app (constantSheaf R T) ≫
            ((godementConstantNat R T).extendXIso ComplexShape.embeddingUpNat
              (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv := by
  let M := constantSheaf R T
  let K := godementConstantNat R T
  let u := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
    (NativeGodement.augmentation R T).app M ≫
      (K.extendXIso ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv
  apply CodexAIGC.ClosedSingleDegreeChainMap.exists_map M (extendNat K) u
  have hz : (NativeGodement.augmentation R T).app M ≫ K.d 0 1 = 0 := by
    change (NativeGodement.augmentation R T).app M ≫
      ((NativeGodement.quotientProjection R T).app M ≫
        (NativeGodement.augmentation R T).app ((NativeGodement.quotientFunctor R T).obj M)) = 0
    rw [← Category.assoc]
    have h := NatTrans.congr_app (cokernel.condition (NativeGodement.augmentation R T)) M
    change (NativeGodement.augmentation R T).app M ≫
      (NativeGodement.quotientProjection R T).app M = 0 at h
    rw [h, zero_comp]
  change u ≫ (K.extend ComplexShape.embeddingUpNat).d 0 1 = 0
  rw [K.extend_d_eq ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f 1 = (1 : ℤ) from rfl)]
  dsimp [u]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((NativeGodement.augmentation R T).app M), hz, zero_comp, comp_zero]

def godementConstantAugmentation (R : Type) [CommRing R] (T : TopCat) :=
  Classical.choose (exists_godementConstantAugmentation R T)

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

namespace CodexTauToWeight69

private theorem inclusion_iso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p : ℕ) (m : ℤ) (hpm : (p : ℤ) ≤ m) : IsIso (logWeightSheafInclusion D p m) := by
  let α : logWeightPresheaf D p m ⟶ logFormPresheaf D p :=
    { app := fun V => ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        rfl }
  haveI : ∀ V, IsIso (α.app V) := by
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun _ _ h => Subtype.ext h,?_⟩
    intro a
    have ha : a ∈ logWeightSubmodule D V.unop p m := by
      rw [logarithmic_weight_exhaustive D V.unop p m hpm]
      trivial
    exact ⟨⟨a,ha⟩,rfl⟩
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  change IsIso (F.map α)
  infer_instance

private theorem component_full {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (m n : ℤ) (hn : n ≤ m) : IsIso ((logWeightSubcomplex D m).arrow.f n) := by
  by_cases h0 : 0 ≤ n
  · lift n to ℕ using h0 with p hp
    subst n
    haveI := inclusion_iso D p m hn
    apply CanonicalToDegreeFull.component_full (logWeightSubcomplex D m).arrow p
      (logarithmicTermIso D p)
    refine (Classical.choose_spec (exists_logWeightSubcomplex D m) p).trans ?_
    rw [imageSubobject_mono,Subobject.mk_eq_top_of_isIso]
  · have hz : IsZero ((logarithmicDeRham D).X n) := by
      haveI : (logarithmicDeRham D).IsStrictlyGE 0 :=
        inferInstanceAs (CochainComplex.IsStrictlyGE
          ((logarithmicDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)
      exact (logarithmicDeRham D).isZero_of_isStrictlyGE 0 n (by omega)
    haveI : Mono ((logWeightSubcomplex D m).arrow.f n) :=
      inferInstanceAs (Mono ((HomologicalComplex.eval (ModuleSheaf ℂ X.space)
        (ComplexShape.up ℤ) n).map (logWeightSubcomplex D m).arrow))
    have hs := IsZero.of_mono ((logWeightSubcomplex D m).arrow.f n) hz
    exact isIso_of_source_target_iso_zero _ hs.isoZero hz.isoZero

private theorem canonical_le {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℤ) :
    (logCanonical D).weight.step m ≤ (logBifiltered D).weightFrontend.weight.step m := by
  have heq : (logCanonical D).weight.step m = canonicalSubcomplex (logarithmicDeRham D) m :=
    Classical.choose_spec (exists_canonicalWeight (logarithmicDeRham D)) m
  have hK : SubcomplexOfDegreeSubobjects.CanonicalCondition (logarithmicDeRham D) m
      ((logCanonical D).weight.step m) :=
    heq.symm ▸ Classical.choose_spec (exists_canonicalSubcomplex (logarithmicDeRham D) m)
  exact CanonicalToDegreeFull.le m _ _ hK (component_full D m)

private theorem exists_map {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    ∃! u : WeightedMap (logCanonical D) (logBifiltered D).weightFrontend,
      u.chainMap = 𝟙 (logarithmicDeRham D) := by
  let u : WeightedMap (logCanonical D) (logBifiltered D).weightFrontend :=
    { chainMap := 𝟙 _
      weightMap := fun m => Subobject.ofLE _ _ (canonical_le D m)
      comm := by intro m; simp }
  refine ⟨u,rfl,?_⟩
  intro v hv
  exact WeightedMap.ext hv

end CodexTauToWeight69

theorem exists_tauToWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    ∃! u : WeightedMap (logCanonical D) (logBifiltered D).weightFrontend,
      u.chainMap = 𝟙 (logarithmicDeRham D) := by exact CodexTauToWeight69.exists_map D

def tauToWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_tauToWeight D)

/-- Lemma 4.9(1): an actual filtered quasi-isomorphism, for every weight grade. -/
theorem lemma_4_9_1 {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    FilteredQuasiIso ℂ X.space (tauToWeight D) := by
  let B := (logBifiltered D).weightFrontend
  let W : Increasing ℂ X.space B.complex := (logCanonical D).weight
  have hW (m : ℤ) : SubcomplexOfDegreeSubobjects.CanonicalCondition B.complex m (W.step m) := by
    have he : W.step m = canonicalSubcomplex (logarithmicDeRham D) m :=
      Classical.choose_spec (exists_canonicalWeight (logarithmicDeRham D)) m
    exact he.symm ▸ Classical.choose_spec (exists_canonicalSubcomplex (logarithmicDeRham D) m)
  exact WeightTruncationComparisonOfCanonical.filteredQuasiIso B W
    (tauToWeight D) hW (Classical.choose_spec (exists_tauToWeight D)).1
    (LogWeightGradeConcentration.homology_zero D)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
