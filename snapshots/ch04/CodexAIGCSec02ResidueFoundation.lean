import CodexAIGCSec02ResidueComplex
import CodexAIGCSec02ResidueDegreeBoundary
import CodexAIGCSec02PointwiseResidueRestriction
import CodexAIGCSec02ResidueLogarithmicSections
import CodexAIGCSec02ResidueDifferential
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
import CodexAIGCOrdinaryToLogComplex

/-! IV.2: the residue is fixed by its coordinate formula, then sheafified.
The local formulas give a unique logarithmic section on every open set. -/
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

private theorem exists_residueSections_solution {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (q : ℕ) (V : Opens X.space) :
    ∃ L : LogarithmicForm D V (I.card+q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q,
      ResidueSectionsLaw D I q V L := by
  let h := Sec02ResidueDifferential.derivativeLaw D I q V
  exact ⟨Sec02ResidueLogarithmicSections.linear D I q V h,
    Sec02ResidueLogarithmicSections.law D I q V h⟩

theorem exists_residueSections {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (q : ℕ) (V : Opens X.space) :
    ∃! L : LogarithmicForm D V (I.card+q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q,
      ResidueSectionsLaw D I q V L := by
  obtain ⟨L, hL⟩ := exists_residueSections_solution D I q V
  exact ⟨L, hL, fun R hR => Sec02ResidueLocalNumerator.uniqueness D I q V R L hR hL⟩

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
          (residueSections D I q V a) := by
  let h := Sec02ResidueDifferential.derivativeLaw D I q V
  let h' := Sec02ResidueDifferential.derivativeLaw D I (q + 1) V
  have eq_linear : residueSections D I q V =
      Sec02ResidueLogarithmicSections.linear D I q V h :=
    Sec02ResidueLocalNumerator.uniqueness D I q V _ _
      (residueSections_local_formula D I q V)
      (Sec02ResidueLogarithmicSections.law D I q V h)
  have eq_linear' : residueSections D I (q + 1) V =
      Sec02ResidueLogarithmicSections.linear D I (q + 1) V h' :=
    Sec02ResidueLocalNumerator.uniqueness D I (q + 1) V _ _
      (residueSections_local_formula D I (q + 1) V)
      (Sec02ResidueLogarithmicSections.law D I (q + 1) V h')
  rw [eq_linear', eq_linear]
  apply Subtype.ext
  change Sec02ResidueCleanHolomorphic.cleanSection (q := q + 1)
      (logFormDerivative D V (I.card + q) a) =
    (-1 : ℂ)^I.card • formDerivative (intersectionModel D I).analytic
      (Sec02ResiduePointValue.cleanOpen D I V) q (Sec02ResidueCleanHolomorphic.cleanSection a)
  have hs : (-1 : ℂ)^I.card * (-1 : ℂ)^I.card = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [h a, smul_smul, hs, one_smul]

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

private theorem residueSections_lowest_derivative {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) (p : ℕ) (h : p + 1 = I.card) (V : Opens X.space)
    (a : LogarithmicForm D V p) :
    residueSections D I 0 V
      (cast (congrArg (LogarithmicForm D V) h) (logFormDerivative D V p a)) = 0 := by
  let hd := Sec02ResidueDifferential.derivativeLaw D I 0 V
  let R := Sec02ResidueLogarithmicSections.linear D I 0 V hd
  have heq : residueSections D I 0 V = R :=
    Sec02ResidueLocalNumerator.uniqueness D I 0 V _ _
      (residueSections_local_formula D I 0 V) (Sec02ResidueLogarithmicSections.law D I 0 V hd)
  rw [heq]
  apply Subtype.ext
  change Sec02ResidueCleanHolomorphic.cleanSection (q := 0)
    (cast (congrArg (LogarithmicForm D V) h) (logFormDerivative D V p a)) = 0
  exact Sec02ResidueDegreeBoundary.clean_derivative_zero h a

private theorem exists_residueMap_solution {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    ∃ r : logarithmicDeRham D ⟶ residueTarget D I, ResidueChainLaw D I r := by 
  let R : Sec02ResidueSheafMap.SectionFamily D I := residueSections D I
  have hr : Sec02ResidueSheafMap.RestrictionLaw D I R := by
    intro q V W h
    exact residueSections_restrict D I q h
  have hd : Sec02ResidueSheafMap.DifferentialLaw D I R := by
    intro q V a
    exact residueSections_derivative D I q V a
  have hb : Sec02ResidueComplex.BoundaryLaw D I R :=
    residueSections_lowest_derivative D I
  let f : logarithmicDeRham D ⟶ residueTarget D I :=
    Sec02ResidueComplex.map D I R hr hd hb
  have hf : ResidueChainLaw D I f := by
    intro q V a
    exact Sec02ResidueComplex.map_apply D I R hr hd hb q V a
  exact ⟨f, hf⟩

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

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
