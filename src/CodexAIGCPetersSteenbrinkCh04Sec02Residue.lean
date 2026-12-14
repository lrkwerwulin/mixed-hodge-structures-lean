import CodexAIGCOrdinaryToLogComplex
import CodexAIGCSec02PointwiseResidueRestriction
import CodexAIGCLogFormGluing
import CodexAIGCRegularLogarithmicPole
import CodexAIGCAnalyticImmersionFactor
import CodexAIGCImmersionAtlasEquivalence
import CodexAIGCChartHolomorphicComposition
import CodexAIGCHolomorphicShiftedPullback
import CodexAIGCPetersSteenbrinkCh04Sec02Geometry
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.CategoryTheory.Sites.Sheafification
import CodexAIGCAnalyticAlternatingPullback
import CodexAIGCHolomorphicPullbackCoordinates
import CodexAIGCHolomorphicPullbackForms

/-! IV.2: the residue is fixed by its coordinate formula, then sheafified.
The defining formulas are local on the corresponding open sets. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

/-- Definition 4.5. Each test takes place on a neighborhood of the
evaluation point contained in both the open set and an adapted chart.
The ordered left normal contraction is taken on the clean stratum. -/
abbrev ResidueSectionsLaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (q : ℕ) (V : Opens X.space)
    (L : LogarithmicForm D V (I.card+q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q) : Prop :=
  Sec02PointwiseResidueLaw.Law D I q V L

/-- The local residue formula determines the section map on any open set. -/
theorem residueSections_unique {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (q : ℕ) (V : Opens X.space)
    (L R : LogarithmicForm D V (I.card+q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q)
    (hL : ResidueSectionsLaw D I q V L) (hR : ResidueSectionsLaw D I q V R) : L = R :=
  Sec02ResidueLocalNumerator.uniqueness D I q V L R hL hR

private theorem exists_residueSections_solution {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (q : ℕ) (V : Opens X.space) :
    ∃ L : LogarithmicForm D V (I.card+q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q,
      ResidueSectionsLaw D I q V L := by sorry

theorem exists_residueSections {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (q : ℕ) (V : Opens X.space) :
    ∃! L : LogarithmicForm D V (I.card+q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q,
      ResidueSectionsLaw D I q V L := by
  obtain ⟨L, hL⟩ := exists_residueSections_solution D I q V
  exact ⟨L, hL, fun R hR => residueSections_unique D I q V R L hR hL⟩

def residueSections {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (q : ℕ) (V : Opens X.space) :=
  Classical.choose (exists_residueSections D I q V)

theorem residueSections_local_formula {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (q : ℕ) (V : Opens X.space) :
    ResidueSectionsLaw D I q V (residueSections D I q V) :=
  (Classical.choose_spec (exists_residueSections D I q V)).1

theorem residueSections_restrict {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (q : ℕ) {V W : Opens X.space} (h : W ≤ V) :
    (logFormRestrict (intersectionBoundary D I).divisor
      (Sec02PointwiseResidueRestriction.stratumRestriction D I h) q).comp (residueSections D I q V) =
      (residueSections D I q W).comp (logFormRestrict D h (I.card+q)) :=
  Sec02PointwiseResidueRestriction.restriction D I q h _ _
    (residueSections_local_formula D I q V) (residueSections_local_formula D I q W)

theorem residueSections_derivative {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (q : ℕ) (V : Opens X.space) (a : LogarithmicForm D V (I.card+q)) :
    residueSections D I (q+1) V
      (by simpa [Nat.add_assoc] using logFormDerivative D V (I.card+q) a) =
      (-1 : ℂ)^I.card •
        logFormDerivative (intersectionBoundary D I).divisor (stratumOpen D I V) q
          (residueSections D I q V a) := by sorry

def logSectionUnit {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    logFormPresheaf D p ⟶ (logarithmicFormSheaf D p).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℂ)).unit.app (logFormPresheaf D p)

theorem logFormPresheaf_isSheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X.space) (logFormPresheaf D p) := by exact CodexAIGC.LogFormGluing.isSheaf X D p

instance logSectionUnit_isIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : IsIso (logSectionUnit D p) := by exact CategoryTheory.isIso_toSheafify (Opens.grothendieckTopology X.space) (logFormPresheaf_isSheaf D p)

def residueTarget {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : Complex ℂ X.space :=
  (CochainComplex.shiftFunctor (ModuleSheaf ℂ X.space) (-(I.card : ℤ))).obj
    (directImageComplex ℂ (intersectionModel D I).map
      (logarithmicDeRham (intersectionBoundary D I).divisor))

def residueTargetTermIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (q : ℕ) :
    (residueTarget D I).X ((I.card+q : ℕ) : ℤ) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).obj
        (logarithmicFormSheaf (intersectionBoundary D I).divisor q) :=
  (CochainComplex.shiftFunctorObjXIso
    (directImageComplex ℂ (intersectionModel D I).map
      (logarithmicDeRham (intersectionBoundary D I).divisor))
    (-(I.card : ℤ)) ((I.card+q : ℕ) : ℤ) (q : ℤ) (by omega)) ≪≫
  (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).mapIso
    (logarithmicTermIso (intersectionBoundary D I).divisor q)

def ResidueChainLaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (r : logarithmicDeRham D ⟶ residueTarget D I) : Prop :=
  ∀ (q : ℕ) (V : Opens X.space) (a : LogarithmicForm D V (I.card+q)),
    ((((logarithmicTermIso D (I.card+q)).inv ≫ r.f (I.card+q) ≫
        (residueTargetTermIso D I q).hom).hom.app (op V)).hom)
        (((logSectionUnit D (I.card+q)).app (op V)).hom a) =
      (((logSectionUnit (intersectionBoundary D I).divisor q).app
        (op (stratumOpen D I V))).hom (residueSections D I q V a))

/-- The defining formula determines the sheaf map in every degree. -/
theorem residueMap_unique {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (r s : logarithmicDeRham D ⟶ residueTarget D I)
    (hr : ResidueChainLaw D I r) (hs : ResidueChainLaw D I s) : r = s := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : (I.card : ℤ) ≤ n
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have hnq : n = ((I.card + q : ℕ) : ℤ) := by omega
    subst n
    let e := logarithmicTermIso D (I.card + q)
    let f := residueTargetTermIso D I q
    apply (cancel_epi e.inv).1
    apply (cancel_mono f.hom).1
    simp only [Category.assoc]
    apply (sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map_injective
    apply NatTrans.ext
    funext V
    haveI : IsIso (logSectionUnit D (I.card + q)) := logSectionUnit_isIso D _
    haveI : IsIso ((logSectionUnit D (I.card + q)).app V) :=
      NatIso.isIso_app_of_isIso (logSectionUnit D (I.card + q)) V
    apply (cancel_epi ((logSectionUnit D (I.card + q)).app V)).1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (hr q V.unop a).trans (hs q V.unop a).symm
  · let E := (intersectionBoundary D I).divisor
    have hz : IsZero ((logarithmicDeRham E).X (n + -(I.card : ℤ))) :=
      (logarithmicDeRhamNat E).isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro q hq
        have hq' : (q : ℤ) = n + -(I.card : ℤ) := hq
        have hnonneg := Int.natCast_nonneg q
        omega)
    exact ((TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).map_isZero hz).eq_of_tgt _ _

private theorem exists_residueMap_solution {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    ∃ r : logarithmicDeRham D ⟶ residueTarget D I, ResidueChainLaw D I r := by sorry

theorem exists_residueMap {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    ∃! r : logarithmicDeRham D ⟶ residueTarget D I, ResidueChainLaw D I r := by
  obtain ⟨r, hr⟩ := exists_residueMap_solution D I
  exact ⟨r, hr, fun s hs => residueMap_unique D I s r hs hr⟩

/-- Definition 4.5: a genuine map of shifted complexes of sheaves. -/
def residueMap {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : logarithmicDeRham D ⟶ residueTarget D I :=
  Classical.choose (exists_residueMap D I)

theorem residueMap_local_formula {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    ResidueChainLaw D I (residueMap D I) :=
  (Classical.choose_spec (exists_residueMap D I)).1

def ordinaryResidueTarget {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : Complex ℂ X.space :=
  (CochainComplex.shiftFunctor (ModuleSheaf ℂ X.space) (-(I.card : ℤ))).obj
    (directImageComplex ℂ (intersectionModel D I).map
      (holomorphicDeRham (intersectionModel D I).analytic))

def ordinaryResidueInclusion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    ordinaryResidueTarget D I ⟶ residueTarget D I :=
  (CochainComplex.shiftFunctor (ModuleSheaf ℂ X.space) (-(I.card : ℤ))).map
    (directImageComplexMap ℂ (intersectionModel D I).map
      (ordinaryToLog (intersectionBoundary D I).divisor))

theorem exists_restrictedResidue {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    ∃! r : (logWeightSubcomplex D I.card : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I,
      r ≫ ordinaryResidueInclusion D I =
        (logWeightSubcomplex D I.card).arrow ≫ residueMap D I := by sorry

def restrictedResidue {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) :=
  Classical.choose (exists_restrictedResidue D I)

/-- The map in Lemma 4.6 is the factorization of the corrected
Definition 4.5 map through holomorphic forms on the stratum. -/
theorem restrictedResidue_factors {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    restrictedResidue D I ≫ ordinaryResidueInclusion D I =
      (logWeightSubcomplex D I.card).arrow ≫ residueMap D I :=
  (Classical.choose_spec (exists_restrictedResidue D I)).1

theorem lemma_4_6_surjective {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    Epi (restrictedResidue D I) := by sorry

def residueSumTarget {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    Complex ℂ X.space :=
  (CochainComplex.shiftFunctor (ModuleSheaf ℂ X.space) (-(m : ℤ))).obj
    (directImageComplex ℂ (multipleIntersectionModel D m).map
      (holomorphicDeRham (multipleIntersectionModel D m).analytic))

/-- Component assembly uses the coproduct topology on D(m); its identification
is fixed by the actual inclusions of the disjoint summands. -/
def stratumCoproductInclusion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :
    (intersectionModel D I.val).analytic.space ⟶ (multipleIntersectionModel D m).analytic.space :=
  TopCat.ofHom ⟨fun x => (multipleIntersectionModel D m).underlying.symm
    ⟨I, (intersectionModel D I.val).underlying x⟩, by
      exact (multipleIntersectionModel D m).underlying.symm.continuous.comp
        (continuous_sigmaMk.comp (intersectionModel D I.val).underlying.continuous)⟩

def HolomorphicPullbackLaw (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (V : Opens Y.space) (p : ℕ)
    (L : HolomorphicForm Y V p →ₗ[ℂ]
      HolomorphicForm X (Opens.comap f.hom V) p) : Prop :=
  ∀ a (e : Chart X) (g : Chart Y) (x : X.space),
    f x ∈ V → x ∈ e.val.source → f x ∈ g.val.source →
    ∀ v : Fin p → Coordinates X,
      (L a).val e (e.val x) v =
        a.val g (g.val (f x))
          (fun j => fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val x) (v j))

theorem exists_holomorphicPullbackSections (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
    (V : Opens Y.space) (p : ℕ) :
    ∃! L : HolomorphicForm Y V p →ₗ[ℂ]
      HolomorphicForm X (Opens.comap f.hom V) p,
      HolomorphicPullbackLaw X Y f V p L := by
  exact CodexAIGC.HolomorphicPullbackForms.exists_map f hf V p

def holomorphicPullbackSections (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
    (V : Opens Y.space) (p : ℕ) :=
  Classical.choose (exists_holomorphicPullbackSections X Y f hf V p)

def holomorphicSectionUnit (X : AnalyticManifold) (p : ℕ) :
    holomorphicFormPresheaf X p ⟶ (holomorphicFormSheaf X p).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℂ)).unit.app (holomorphicFormPresheaf X p)

def ordinaryResidueTargetTermIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) (q : ℕ) :
    (ordinaryResidueTarget D I).X ((I.card+q : ℕ) : ℤ) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).obj
        (holomorphicFormSheaf (intersectionModel D I).analytic q) :=
  (CochainComplex.shiftFunctorObjXIso
    (directImageComplex ℂ (intersectionModel D I).map
      (holomorphicDeRham (intersectionModel D I).analytic))
    (-(I.card : ℤ)) ((I.card+q : ℕ) : ℤ) (q : ℤ) (by omega)) ≪≫
  (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).mapIso
    ((holomorphicDeRhamNat (intersectionModel D I).analytic).extendXIso
      ComplexShape.embeddingUpNat rfl)

def residueSumTermIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    (residueSumTarget D m).X ((m+q : ℕ) : ℤ) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (multipleIntersectionModel D m).map).obj
        (holomorphicFormSheaf (multipleIntersectionModel D m).analytic q) :=
  (CochainComplex.shiftFunctorObjXIso
    (directImageComplex ℂ (multipleIntersectionModel D m).map
      (holomorphicDeRham (multipleIntersectionModel D m).analytic))
    (-(m : ℤ)) ((m+q : ℕ) : ℤ) (q : ℤ) (by omega)) ≪≫
  (TopCat.Sheaf.pushforward (ModuleCat ℂ) (multipleIntersectionModel D m).map).mapIso
    ((holomorphicDeRhamNat (multipleIntersectionModel D m).analytic).extendXIso
      ComplexShape.embeddingUpNat rfl)

theorem stratumCoproductInclusion_holomorphic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :
    IsHolomorphicMap (intersectionModel D I.val).analytic
      (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I) := by
  let A := intersectionModel D I.val
  let B := multipleIntersectionModel D m
  let ambient := SNCIntersectionCoproduct.map D m
  let h := B.underlying
  let u : A.analytic.space ⟶ SNCIntersectionCoproduct.Space D m :=
    TopCat.ofHom ⟨fun y => ⟨I,A.underlying y⟩,
      continuous_sigmaMk.comp A.underlying.continuous⟩
  have hfu : ∀ y, A.map y = ambient (u y) := fun _ => rfl
  have hu : AnalyticImmersionCoordinates.Holomorphic (B := A.analytic)
      (X := SNCIntersectionCoproduct.manifold D m) u :=
    AnalyticImmersionFactor.all_charts ambient A.map u hfu A.holomorphicImmersion.1
      (SNCIntersectionCoproduct.patch D m) (SNCIntersectionCoproduct.covers D m)
  let v : (SNCIntersectionCoproduct.manifold D m).space ⟶ B.analytic.space :=
    TopCat.ofHom ⟨h.symm,h.symm.continuous⟩
  have hfv : ∀ y, B.map y = ambient (h y) := fun _ => rfl
  have hv : AnalyticImmersionCoordinates.Holomorphic (B := SNCIntersectionCoproduct.manifold D m)
      (X := B.analytic) v :=
    ImmersionAtlasEquivalence.inverse ambient B.map h hfv B.holomorphicImmersion.1
      (SNCIntersectionCoproduct.patch D m) (SNCIntersectionCoproduct.covers D m)
      B.dimension_eq B.holomorphicImmersion.2
  exact ChartHolomorphicComposition.comp A.analytic (SNCIntersectionCoproduct.manifold D m)
    B.analytic u v hu hv


/-- The ordinary summand restriction is characterized by actual pullback on forms.
Both native sheafifications and the shift term isomorphisms occur in the law. -/
theorem stratumCoproductOpen_eq {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m)
    (V : Opens X.space) :
    Opens.comap (stratumCoproductInclusion D m I).hom
      (Opens.comap (multipleIntersectionModel D m).map.hom V) =
        stratumOpen D I.val V := by
  ext x
  change ((multipleIntersectionModel D m).underlying
    ((multipleIntersectionModel D m).underlying.symm
      ⟨I,(intersectionModel D I.val).underlying x⟩)).2.val ∈ V ↔
        ((intersectionModel D I.val).underlying x).val ∈ V
  rw [Homeomorph.apply_symm_apply]

def SummandRestrictionLaw {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m)
    (r : residueSumTarget D m ⟶ ordinaryResidueTarget D I.val) : Prop :=
  ∀ (q : ℕ) (V : Opens X.space)
    (a : HolomorphicForm (multipleIntersectionModel D m).analytic
      (Opens.comap (multipleIntersectionModel D m).map.hom V) q),
    let b := holomorphicPullbackSections (intersectionModel D I.val).analytic
      (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I)
      (stratumCoproductInclusion_holomorphic D m I)
      (Opens.comap (multipleIntersectionModel D m).map.hom V) q a
    ((((residueSumTermIso D m q).inv ≫ r.f (m+q) ≫
      (by simpa [I.property] using (ordinaryResidueTargetTermIso D I.val q).hom)).hom.app
        (op V)).hom)
      (((holomorphicSectionUnit (multipleIntersectionModel D m).analytic q).app
        (op (Opens.comap (multipleIntersectionModel D m).map.hom V))).hom a) =
    (((holomorphicSectionUnit (intersectionModel D I.val).analytic q).app
      (op (stratumOpen D I.val V))).hom (by
        change HolomorphicForm (intersectionModel D I.val).analytic (stratumOpen D I.val V) q
        simpa only [stratumCoproductOpen_eq D m I V] using b))

theorem exists_ordinarySummandRestriction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :
    ∃! r : residueSumTarget D m ⟶ ordinaryResidueTarget D I.val,
      SummandRestrictionLaw D m I r := by
  rcases I with ⟨J,hJ⟩
  subst m
  let m := J.card
  let I : IntersectionIndex D m := ⟨J,rfl⟩
  change ∃! r : residueSumTarget D m ⟶ ordinaryResidueTarget D I.val,
    SummandRestrictionLaw D m I r
  let A := (intersectionModel D I.val).analytic
  let B := (multipleIntersectionModel D m).analytic
  let f := stratumCoproductInclusion D m I
  let g := (multipleIntersectionModel D m).map
  let h := (intersectionModel D I.val).map
  let hf := stratumCoproductInclusion_holomorphic D m I
  have hfg : f ≫ g = h := by
    ext x
    change ((multipleIntersectionModel D m).underlying
      ((multipleIntersectionModel D m).underlying.symm
        ⟨I,(intersectionModel D I.val).underlying x⟩)).2.val =
      ((intersectionModel D I.val).underlying x).val
    rw [Homeomorph.apply_symm_apply]
  have hL (V : Opens B.space) (p : ℕ) :
      holomorphicPullbackSections A B f hf V p =
        CodexAIGC.HolomorphicPullbackForms.linear f hf V p := by
    exact ((Classical.choose_spec (exists_holomorphicPullbackSections A B f hf V p)).2
      (CodexAIGC.HolomorphicPullbackForms.linear f hf V p)
        (CodexAIGC.HolomorphicPullbackForms.linear_law f hf V p)).symm
  dsimp only [A,B,f,hf] at hL
  have he : ∀ r : residueSumTarget D m ⟶ ordinaryResidueTarget D I.val,
      SummandRestrictionLaw D m I r ↔
        CodexAIGC.HolomorphicShiftedPullback.overLaw f hf g h hfg
          (stratumCoproductOpen_eq D m I) m I.val.card I.property r := by
    intro r
    simp only [SummandRestrictionLaw,CodexAIGC.HolomorphicShiftedPullback.overLaw]
    apply forall_congr'
    intro q
    apply forall_congr'
    intro V
    apply forall_congr'
    intro a
    simp only [
      hL,holomorphicSectionUnit,CodexAIGC.HolomorphicPullbackSheaf.unit,
      residueSumTermIso,ordinaryResidueTargetTermIso,
      CodexAIGC.HolomorphicPushPull.shiftedTermIso,CodexAIGC.HolomorphicPushPull.termIso,
      stratumOpen,f,g,h,hf,A,B,Nat.cast_add,I.property,id_eq,
      eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq,CodexAIGC.HolomorphicPullbackComplex.push]
    congr! 6
    congr 1
    exact (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))).symm
  obtain ⟨r,hr,hu⟩ := CodexAIGC.HolomorphicShiftedPullback.exists_map_over
    f hf g h hfg (stratumCoproductOpen_eq D m I) m I.val.card I.property
  exact ⟨r,(he r).2 hr,fun s hs => hu s ((he s).1 hs)⟩

def ordinarySummandRestriction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :=
  Classical.choose (exists_ordinarySummandRestriction D m I)

theorem exists_residueSum {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    ∃! r : (logWeightSubcomplex D m : Complex ℂ X.space) ⟶ residueSumTarget D m,
      ∀ I : IntersectionIndex D m,
        r ≫ ordinarySummandRestriction D m I =
          (by simpa [I.property] using restrictedResidue D I.val) := by sorry

def residueSum {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :=
  Classical.choose (exists_residueSum D m)

theorem residueSum_annihilates_lower_weight {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    (logWeight D).gradedInclusion m ≫ residueSum D m = 0 := by sorry

def gradedResidue {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    (logWeight D).graded m ⟶ residueSumTarget D m :=
  cokernel.desc _ (residueSum D m) (residueSum_annihilates_lower_weight D m)

/-- Each summand of the graded residue comes from the same restricted
Definition 4.5 map. -/
theorem gradedResidue_component {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :
    (logWeight D).gradedProjection m ≫ gradedResidue D m ≫
        ordinarySummandRestriction D m I =
      (by simpa only [logWeight, I.property] using restrictedResidue D I.val) := by
  rw [← Category.assoc, gradedResidue, Increasing.gradedProjection, cokernel.π_desc]
  exact (Classical.choose_spec (exists_residueSum D m)).1 I

/-- Lemma 4.6 asserts an isomorphism of complexes, stronger than a quasi-isomorphism. -/
theorem lemma_4_6_graded_isomorphism {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) : IsIso (gradedResidue D m) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
