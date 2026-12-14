import CodexAIGCLiteralTateInclusion
import CodexAIGCOrdinaryCohomologyDisjointProduct
import CodexAIGCFiniteClosedPushforward
import CodexAIGCFiniteSigmaClosedCover
import CodexAIGCDirectImageCochainFunctor
import CodexAIGCPetersSteenbrinkCh04Sec03Cohomology
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology
import CodexAIGCPetersSteenbrinkCh04CoefficientCohomology
import CodexAIGCNativeGodementSectionsNativeWeightGradedIso

/-! Proposition 4.10: the actual rational weight E_1, literal rational Tate
residue complex, normalized derived residue isomorphism and alternating Gysin. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison

def rationalLatticeSheaf (T : TopCat) (w : ℤ) : ModuleSheaf ℚ T :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj
    (ModuleCat.of ℚ (TateComplexLattice.Carrier ℚ w))

def rationalLatticeComplex (T : TopCat) (w : ℤ) : Complex ℚ T :=
  (HomologicalComplex.single (ModuleSheaf ℚ T) (.up ℤ) 0).obj (rationalLatticeSheaf T w)

def rationalResidueTarget {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (m : ℕ) : Complex ℚ X.space :=
  (CochainComplex.shiftFunctor (ModuleSheaf ℚ X.space) (-(m : ℤ))).obj
    (directImageComplex ℚ (multipleIntersectionModel D m).map
      (rationalLatticeComplex (multipleIntersectionModel D m).analytic.space (-(m : ℤ))))

theorem rationalResidueTarget_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    ∃ n : ℤ, (rationalResidueTarget D m).IsStrictlyGE n := by
  let A := multipleIntersectionModel D m
  let F : ModuleSheaf ℚ A.analytic.space ⥤ ModuleSheaf ℚ X.space :=
    TopCat.Sheaf.pushforward (ModuleCat ℚ) A.map
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℚ) A.map).isRightAdjoint
  let C := directImageComplex ℚ A.map (rationalLatticeComplex A.analytic.space (-(m : ℤ)))
  letI : CochainComplex.IsStrictlyGE C 0 := by
    refine (CochainComplex.isStrictlyGE_iff C 0).2 ?_
    intro i hi
    exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      (rationalLatticeSheaf A.analytic.space (-(m : ℤ))) i (by omega))
  exact ⟨(m : ℤ), C.isStrictlyGE_shift 0 (-(m : ℤ)) m (by omega)⟩

def rationalResiduePlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    CochainComplex.Plus (ModuleSheaf ℚ X.space) :=
  ⟨rationalResidueTarget D m, rationalResidueTarget_bounded D m⟩

def rationalResidueTermIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    (rationalResidueTarget D m).X m ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D m).map).obj
        (rationalLatticeSheaf (multipleIntersectionModel D m).analytic.space (-(m : ℤ))) :=
  (CochainComplex.shiftFunctorObjXIso
    (directImageComplex ℚ (multipleIntersectionModel D m).map
      (rationalLatticeComplex (multipleIntersectionModel D m).analytic.space (-(m : ℤ))))
    (-(m : ℤ)) m 0 (by omega)) ≪≫
  (TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D m).map).mapIso
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      (rationalLatticeSheaf (multipleIntersectionModel D m).analytic.space (-(m : ℤ))))

def RationalResidueLaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)
    (u : rationalResidueTarget D m ⟶
      (restrictComplex X.space (algebraMap ℚ ℂ)).obj (residueSumTarget D m)) : Prop :=
  ∀ (V : Opens X.space) (t : TateComplexLattice.Carrier ℚ (-(m : ℤ))),
    ((((rationalResidueTermIso D m).inv ≫ u.f m ≫
      (restrict X.space (algebraMap ℚ ℂ)).map (residueSumDegreeZeroIso D m).hom).hom.app
        (op V)).hom)
      ((((sheafificationAdjunction
        (Opens.grothendieckTopology (multipleIntersectionModel D m).analytic.space)
        (ModuleCat ℚ)).unit.app
          ((Functor.const (Opens (multipleIntersectionModel D m).analytic.space)ᵒᵖ).obj
            (ModuleCat.of ℚ (TateComplexLattice.Carrier ℚ (-(m : ℤ)))))).app
              (op (Opens.comap (multipleIntersectionModel D m).map.hom V))).hom t) =
    (((holomorphicSectionUnit (multipleIntersectionModel D m).analytic 0).app
      (op (Opens.comap (multipleIntersectionModel D m).map.hom V))).hom
        (holomorphicConstantForm (multipleIntersectionModel D m).analytic
          (Opens.comap (multipleIntersectionModel D m).map.hom V) (t : ℂ)))

theorem exists_rationalResidueComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    ∃! u : rationalResidueTarget D m ⟶
      (restrictComplex X.space (algebraMap ℚ ℂ)).obj (residueSumTarget D m),
      RationalResidueLaw D m u := by
  exact CodexAIGC.ResidueTateComparison.exists_comparison
    (multipleIntersectionModel D m).map _ (algebraMap ℚ ℂ) m
    (CodexAIGC.ResidueCleanLocus.dense D m) (CodexAIGC.ResidueCleanLocus.refine_open D m)
    (CodexAIGC.ResidueTateComparison.literalInclusion ℚ (-(m : ℤ)))

def rationalResidueComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :=
  Classical.choose (exists_rationalResidueComparison D m)

def restrictedGradedResidueQ {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    restrictPlus X.space (algebraMap ℚ ℂ)
      (weightedGradedPlus (logBifiltered D).weightFrontend m) ⟶
    restrictPlus X.space (algebraMap ℚ ℂ) (residueSumPlus D m) :=
  ⟨(restrictComplex X.space (algebraMap ℚ ℂ)).map (gradedResidue D m)⟩

def rationalResidueComparisonPlus {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    rationalResiduePlus D m ⟶ restrictPlus X.space (algebraMap ℚ ℂ) (residueSumPlus D m) :=
  ⟨rationalResidueComparison D m⟩

theorem exists_rationalResidueDerivedIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℚ X.space)
    ∃ e : W.Q.obj (weightedGradedPlus (canonicalFiltered (godementDirectImagePlus ℚ D)) m) ≅
      W.Q.obj (rationalResiduePlus D m),
      e.hom ≫ W.Q.map (rationalResidueComparisonPlus D m) =
        ((hodgeDeRhamBeta D (algebraMap ℚ ℂ)).graded m).realize W.Q
          (plusLocalization_inverts X.space ℚ) ≫ W.Q.map (restrictedGradedResidueQ D m) := by sorry

def rationalResidueDerivedIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :=
  Classical.choose (exists_rationalResidueDerivedIso D m)

def rationalLatticeBasisIso (T : TopCat) (w : ℤ) :
    rationalLatticeComplex T w ≅ constantComplex ℚ T :=
  (HomologicalComplex.single (ModuleSheaf ℚ T) (.up ℤ) 0).mapIso
    ((CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).mapIso
      (RationalTateTensor.lineBasis w).symm.toModuleIso)

def directImageComplexIso (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    {C E : Complex R S} (e : C ≅ E) : directImageComplex R f C ≅ directImageComplex R f E :=
  Hom.isoOfComponents (fun n =>
    (TopCat.Sheaf.pushforward (ModuleCat R) f).mapIso (Hom.isoApp e n)) (by
      intro i j hij
      have hij' : i+1 = j := hij
      subst j
      simpa only [directImageComplex, CochainComplex.of_d, Functor.mapIso_hom,
        Hom.isoApp_hom, Functor.map_comp] using
        (TopCat.Sheaf.pushforward (ModuleCat R) f).congr_map (e.hom.comm i (i+1)))

def rationalResidueBasisIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    rationalResiduePlus D m ≅
      shiftPlus ℚ X.space
        (directImagePlus ℚ (multipleIntersectionModel D m).map
          (constantPlus ℚ (multipleIntersectionModel D m).analytic.space)) (-(m : ℤ)) where
  hom := ⟨((CochainComplex.shiftFunctor (ModuleSheaf ℚ X.space) (-(m : ℤ))).mapIso
    (directImageComplexIso ℚ (multipleIntersectionModel D m).map
      (rationalLatticeBasisIso (multipleIntersectionModel D m).analytic.space (-(m : ℤ))))).hom⟩
  inv := ⟨((CochainComplex.shiftFunctor (ModuleSheaf ℚ X.space) (-(m : ℤ))).mapIso
    (directImageComplexIso ℚ (multipleIntersectionModel D m).map
      (rationalLatticeBasisIso (multipleIntersectionModel D m).analytic.space (-(m : ℤ))))).inv⟩
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    exact ((CochainComplex.shiftFunctor (ModuleSheaf ℚ X.space) (-(m : ℤ))).mapIso
      (directImageComplexIso ℚ (multipleIntersectionModel D m).map
        (rationalLatticeBasisIso (multipleIntersectionModel D m).analytic.space (-(m : ℤ))))).hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    exact ((CochainComplex.shiftFunctor (ModuleSheaf ℚ X.space) (-(m : ℤ))).mapIso
      (directImageComplexIso ℚ (multipleIntersectionModel D m).map
        (rationalLatticeBasisIso (multipleIntersectionModel D m).analytic.space (-(m : ℤ))))).inv_hom_id

section CodexFiniteClosedPushforwardCompletion
open Topology
namespace CodexMultipleIntersectionDirectImage65
open NativeModuleSheaves

private theorem preservesHomology (R : Type) [CommRing R]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    (TopCat.Sheaf.pushforward (ModuleCat R) (multipleIntersectionModel D m).map).PreservesHomology := by
  let A := multipleIntersectionModel D m
  let U := FiniteSigmaClosedCover.piece A.underlying
  apply FiniteClosedPushforward.preservesHomology R A.map U
  · exact FiniteSigmaClosedCover.disjoint A.underlying
  · exact FiniteSigmaClosedCover.cover A.underlying
  · intro I
    exact FiniteSigmaClosedCover.closed_restriction A.underlying A.map
      (fun J : IntersectionIndex D m => (intersectionInclusion D J.val).hom)
      (fun J => (intersectionSet_closed D J.val).isClosedEmbedding_subtypeVal)
      (by
        intro J z
        change multipleIntersectionMap D m (A.underlying (A.underlying.symm ⟨J,z⟩)) = z.val
        rw [A.underlying.apply_symm_apply]
        rfl) I

private theorem quasiIso (R : Type) [CommRing R]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    QuasiIso (directImageToDerived R (multipleIntersectionModel D m).map
      (constantPlus R (multipleIntersectionModel D m).analytic.space)) := by
  let A := multipleIntersectionModel D m
  let C := constantPlus R A.analytic.space
  let a := nativeComplexInjectiveReplacementι R A.analytic.space C.obj
    (nativePlusLowerBound R A.analytic.space C)
  let F := TopCat.Sheaf.pushforward (ModuleCat R) A.map
  haveI : F.Additive := ⟨by intros;rfl⟩
  haveI : QuasiIso a := by dsimp [a];infer_instance
  haveI : F.PreservesHomology := preservesHomology R D m
  haveI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map a) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology a F
  haveI : QuasiIso (directImageComplexMap R A.map a ≫
      (DirectImageCochainFunctor.nativeIso R A.map _).hom) := by
    rw [DirectImageCochainFunctor.nativeIso_naturality]
    infer_instance
  exact quasiIso_of_comp_right (directImageComplexMap R A.map a)
    (DirectImageCochainFunctor.nativeIso R A.map _).hom

end CodexMultipleIntersectionDirectImage65
end CodexFiniteClosedPushforwardCompletion

theorem multipleIntersection_directImage_quasiIso (R : Type) [CommRing R]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    QuasiIso (directImageToDerived R (multipleIntersectionModel D m).map
      (constantPlus R (multipleIntersectionModel D m).analytic.space)) := by exact CodexMultipleIntersectionDirectImage65.quasiIso R D m

def rationalResidueHyperIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    hypercohomology ℚ X.space (rationalResiduePlus D m) (m+q) ≅
      TwistedCohomology ℚ (multipleIntersectionModel D m).analytic.space q (-(m : ℤ)) := by
  let T := (multipleIntersectionModel D m).analytic.space
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℚ X.space)
  exact (nativeHypercohomologyFunctor ℚ X.space (m+q)).mapIso
      (W.Q.mapIso (rationalResidueBasisIso D m)) ≪≫
    hypercohomologyShiftIso ℚ X.space
      (directImagePlus ℚ (multipleIntersectionModel D m).map (constantPlus ℚ T))
        (-(m : ℤ)) (m+q) ≪≫
    (by
      have he : (m+q : ℤ)+ -(m : ℤ) = (q : ℤ) := by omega
      exact (eqToIso (congrArg (fun k : ℤ => hypercohomology ℚ X.space
        (directImagePlus ℚ (multipleIntersectionModel D m).map (constantPlus ℚ T)) k) he)) ≪≫
        directImageHyperIso ℚ (multipleIntersectionModel D m).map (constantPlus ℚ T)
          (multipleIntersection_directImage_quasiIso ℚ D m) q) ≪≫
    (RationalTateTensor.basisEquiv ℚ (-(m : ℤ)) (ordinaryCohomology ℚ T q)).symm.toModuleIso

instance godementDirectImage_nonnegative (R : Type) [CommRing R]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    (godementDirectImageConstant R D).IsStrictlyGE 0 := by
  refine (CochainComplex.isStrictlyGE_iff _ _).2 ?_
  intro i hi
  letI : CochainComplex.IsStrictlyGE
      (extendNat (godementConstantNat R (TopCat.of D.openComplement))) 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((godementConstantNat R (TopCat.of D.openComplement)).extend ComplexShape.embeddingUpNat) 0)
  let F : ModuleSheaf R (TopCat.of D.openComplement) ⥤ ModuleSheaf R X.space :=
    TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) D.inclusion).isRightAdjoint
  exact F.map_isZero ((extendNat (godementConstantNat R (TopCat.of D.openComplement))).isZero_of_isStrictlyGE
    0 i hi)

def rationalWeightComplex {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    BoundedWeightedCochain ℚ := by
  let C := canonicalFiltered (godementDirectImagePlus ℚ D)
  letI : C.complex.IsStrictlyGE 0 := godementDirectImage_nonnegative ℚ D
  exact C.godementSectionsWeightedWithBound 0

def rationalEOneHyperIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    ModuleCat.of ℚ ((rationalWeightComplex D).weighted.SpectralPage 1 m (m+q)) ≅
      hypercohomology ℚ X.space
        (weightedGradedPlus (canonicalFiltered (godementDirectImagePlus ℚ D)) m) (m+q) := by
  let C := canonicalFiltered (godementDirectImagePlus ℚ D)
  letI : C.complex.IsStrictlyGE 0 := godementDirectImage_nonnegative ℚ D
  exact (rationalWeightComplex D).weighted.eOneComplexHomologyIso m (m+q) ≪≫
    (homologyFunctor (ModuleCat ℚ) (.up ℤ) (m+q)).mapIso
      (C.godementSectionsWeightGradedIso 0 m) ≪≫
    (nativeGodementHypercohomologyComputedIso ℚ X.space
      (weightedGradedPlus C m) (m+q)).symm

def rationalWeightResidueEquiv {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    (rationalWeightComplex D).weighted.SpectralPage 1 m (m+q) ≃ₗ[ℚ]
      TwistedCohomology ℚ (multipleIntersectionModel D m).analytic.space q (-(m : ℤ)) :=
  ((rationalEOneHyperIso D m q) ≪≫
    (nativeHypercohomologyFunctor ℚ X.space (m+q)).mapIso (rationalResidueDerivedIso D m) ≪≫
      rationalResidueHyperIso D m q).toLinearEquiv

def boundaryGysinQ {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {m : ℕ} (I : IntersectionIndex D m) (j : Fin I.val.card) (q : ℕ) :=
  gysinQ (intersectionModel D I.val).analytic
    (intersectionModel D (eraseIntersection D I j).val).analytic
    (boundaryStratumMap D I j) (boundaryStratumMap_immersion D I j)
    (boundaryStratumMap_closed D I j) (boundaryStratumMap_codimension D I j) q

def boundaryTwistedGysinQ {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {m : ℕ} (I : IntersectionIndex D m) (j : Fin I.val.card) (q : ℕ) :
    TwistedCohomology ℚ (intersectionModel D I.val).analytic.space q (-(m : ℤ)) →ₗ[ℚ]
      TwistedCohomology ℚ (intersectionModel D (eraseIntersection D I j).val).analytic.space
        (q+2) (-(m : ℤ)+1) :=
  (RationalTateTensor.basisEquiv ℚ (-(m : ℤ)+1)
    (ordinaryCohomology ℚ (intersectionModel D (eraseIntersection D I j).val).analytic.space
      (q+2))).symm.toLinearMap.comp
    ((boundaryGysinQ D I j q).comp
      (RationalTateTensor.basisEquiv ℚ (-(m : ℤ))
        (ordinaryCohomology ℚ (intersectionModel D I.val).analytic.space q)).toLinearMap)

theorem exists_stratumTwistedProductEquivQ {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) (w : ℤ) :
    ∃! e : TwistedCohomology ℚ (multipleIntersectionModel D m).analytic.space q w ≃ₗ[ℚ]
      ((I : IntersectionIndex D m) →
        TwistedCohomology ℚ (intersectionModel D I.val).analytic.space q w),
      ∀ x (I : IntersectionIndex D m),
        RationalTateTensor.basisEquiv ℚ w
          (ordinaryCohomology ℚ (intersectionModel D I.val).analytic.space q) (e x I) =
        cohomologyPullbackQ (intersectionModel D I.val).analytic
          (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I)
          (stratumCoproductInclusion_holomorphic D m I) q
          (RationalTateTensor.basisEquiv ℚ w
            (ordinaryCohomology ℚ (multipleIntersectionModel D m).analytic.space q) x) := by
  let S := (multipleIntersectionModel D m).analytic.space
  let T := fun I : IntersectionIndex D m => (intersectionModel D I.val).analytic.space
  let f := fun I : IntersectionIndex D m => stratumCoproductInclusion D m I
  let e₀ := RationalTateTensor.basisEquiv ℚ w (ordinaryCohomology ℚ S q)
  let e₁ := fun I => RationalTateTensor.basisEquiv ℚ w (ordinaryCohomology ℚ (T I) q)
  let B : ordinaryCohomology ℚ S q →ₗ[ℚ] (∀ I, ordinaryCohomology ℚ (T I) q) :=
    LinearMap.pi (fun I => (CodexAIGC.CoefficientContinuousCore.pullback ℚ (f I) q).hom)
  have hB : Function.Bijective B := CodexAIGC.OrdinaryCohomologyDisjointProduct.stratum_pullbacks_bijective ℚ D m q
  let e := e₀.trans ((LinearEquiv.ofBijective B hB).trans (LinearEquiv.piCongrRight (fun I => (e₁ I).symm)))
  have he (x : TwistedCohomology ℚ S q w) (I : IntersectionIndex D m) :
      e₁ I (e x I) = cohomologyPullbackQ (intersectionModel D I.val).analytic
        (multipleIntersectionModel D m).analytic (f I) (stratumCoproductInclusion_holomorphic D m I) q (e₀ x) := by
    change e₁ I ((e₁ I).symm ((CodexAIGC.CoefficientContinuousCore.pullback ℚ (f I) q).hom (e₀ x))) = _
    rw [LinearEquiv.apply_symm_apply, cohomologyPullbackQ_eq_continuous]
  refine ⟨e, he, ?_⟩
  intro g hg
  apply LinearEquiv.ext
  intro x
  funext I
  apply (e₁ I).injective
  exact (hg x I).trans (he x I).symm

def stratumTwistedProductEquivQ {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) (w : ℤ) :=
  Classical.choose (exists_stratumTwistedProductEquivQ D m q w)

def alternatingGysinProductQ {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    ((I : IntersectionIndex D m) →
      TwistedCohomology ℚ (intersectionModel D I.val).analytic.space q (-(m : ℤ))) →ₗ[ℚ]
    ((J : IntersectionIndex D (m-1)) →
      TwistedCohomology ℚ (intersectionModel D J.val).analytic.space (q+2) (-(m : ℤ)+1)) where
  toFun x := ∑ I : IntersectionIndex D m, ∑ j : Fin I.val.card,
    (-1 : ℚ)^j.val • Pi.single (eraseIntersection D I j) (boundaryTwistedGysinQ D I j q (x I))
  map_add' := by
    classical
    intro x y
    simp [map_add, Pi.single_add, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    classical
    intro c x
    simp [map_smul, Pi.single_smul, Finset.smul_sum, smul_smul, mul_comm]

def alternatingGysinQ {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    TwistedCohomology ℚ (multipleIntersectionModel D m).analytic.space q (-(m : ℤ)) →ₗ[ℚ]
      TwistedCohomology ℚ (multipleIntersectionModel D (m-1)).analytic.space
        (q+2) (-(m : ℤ)+1) :=
  (stratumTwistedProductEquivQ D (m-1) (q+2) (-(m : ℤ)+1)).symm.toLinearMap.comp
    ((alternatingGysinProductQ D m q).comp
      (stratumTwistedProductEquivQ D m q (-(m : ℤ))).toLinearMap)

/-- Proposition 4.10: d_1=-gamma_m on the genuine rational weight sequence. -/
theorem proposition_4_10 {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) (hm : 1 ≤ m)
    (x : (rationalWeightComplex D).weighted.SpectralPage 1 m (m+q)) :
    (by
      have he : -((m-1 : ℕ) : ℤ) = -(m : ℤ)+1 := by omega
      exact he ▸ rationalWeightResidueEquiv D (m-1) (q+2)
        ((rationalWeightComplex D).weighted.spectralDifferentialTo 1 m (m+q) (m-1 : ℕ)
          ((m-1 : ℕ)+(q+2) : ℕ) (by omega) (by omega) x)) =
      - alternatingGysinQ D m q (rationalWeightResidueEquiv D m q x) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
