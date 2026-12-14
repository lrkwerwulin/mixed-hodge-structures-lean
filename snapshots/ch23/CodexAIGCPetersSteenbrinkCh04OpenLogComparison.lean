import CodexAIGCPetersSteenbrinkCh04Sec01LocalStatements
import CodexAIGCPetersSteenbrinkCh04OrdinaryToLog
import CodexAIGCPetersSteenbrinkCh04ConstantSheafMaps
import CodexAIGCPetersSteenbrinkHolomorphicAugmentation
import CodexAIGCGodementComparisonLift
import CodexAIGCKInjectiveLift

/-! Canonical arrows comparing logarithmic forms with constants on the
open complement. These are used before adding the filtrations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

theorem exists_inverseImageConstant (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! c : constantSheaf R (TopCat.of D.openComplement) ⟶
      (TopCat.Sheaf.pullback (ModuleCat R) D.inclusion).obj (constantSheaf R X.space),
      ∀ (V : Opens X.space) (a : R),
        (c.hom.app (op (Opens.comap D.inclusion.hom V))).hom
          (((constantSectionUnit R (TopCat.of D.openComplement)).app
            (op (Opens.comap D.inclusion.hom V))).hom a) =
          ((((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) D.inclusion).unit.app
            (constantSheaf R X.space)).hom.app (op V)).hom
              (((constantSectionUnit R X.space).app (op V)).hom a)) := by
  let A := constantSheaf R X.space
  let B := (TopCat.Sheaf.pullback (ModuleCat R) D.inclusion).obj A
  let eta := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) D.inclusion).unit.app A
  let U : Opens (TopCat.of D.openComplement) := Opens.comap D.inclusion.hom ⊤
  have hU (O : Opens (TopCat.of D.openComplement)) : O ≤ U := by simp [U]
  let r (O : Opens (TopCat.of D.openComplement)) : op U ⟶ op O := (homOfLE (hU O)).op
  let gamma := (constantSectionUnit R X.space).app (op ⊤) ≫ eta.hom.app (op ⊤)
  let v : (Functor.const (Opens (TopCat.of D.openComplement))ᵒᵖ).obj (ModuleCat.of R R) ⟶ B.obj :=
    { app := fun O => gamma ≫ B.obj.map (r O.unop)
      naturality := by
        intro O P f
        change 𝟙 (ModuleCat.of R R) ≫ (gamma ≫ B.obj.map (r P.unop)) =
          (gamma ≫ B.obj.map (r O.unop)) ≫ B.obj.map f
        rw [Category.id_comp]
        have hf : r O.unop ≫ f = r P.unop := Subsingleton.elim _ _
        have hm := (congrArg (fun t => B.obj.map t) hf).symm.trans
          (B.obj.map_comp (r O.unop) f)
        exact (congrArg (fun t => gamma ≫ t) hm).trans
          (Category.assoc gamma (B.obj.map (r O.unop)) (B.obj.map f)).symm }
  have hv (V : Opens X.space) : v.app (op (Opens.comap D.inclusion.hom V)) =
      (constantSectionUnit R X.space).app (op V) ≫ eta.hom.app (op V) := by
    let f : op (⊤ : Opens X.space) ⟶ op V := (homOfLE (show V ≤ ⊤ from le_top)).op
    have hr : r (Opens.comap D.inclusion.hom V) = (Opens.map D.inclusion).op.map f :=
      Subsingleton.elim _ _
    change gamma ≫ B.obj.map (r _) = _
    rw [hr]
    have he := eta.hom.naturality f
    have hc := (constantSectionUnit R X.space).naturality f
    have hc' : (constantSectionUnit R X.space).app (op ⊤) ≫ A.obj.map f =
        (constantSectionUnit R X.space).app (op V) := by
      change 𝟙 (ModuleCat.of R R) ≫ (constantSectionUnit R X.space).app (op V) =
        (constantSectionUnit R X.space).app (op ⊤) ≫ A.obj.map f at hc
      exact (Category.id_comp _).symm.trans hc |>.symm
    calc
      _ = (constantSectionUnit R X.space).app (op ⊤) ≫
          (A.obj.map f ≫ eta.hom.app (op V)) := by
        exact congrArg (fun t => (constantSectionUnit R X.space).app (op ⊤) ≫ t) he.symm
      _ = _ := by rw [← Category.assoc, hc']
  let E := (sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of D.openComplement))
    (ModuleCat R)).homEquiv ((Functor.const (Opens (TopCat.of D.openComplement))ᵒᵖ).obj (ModuleCat.of R R)) B
  refine ⟨E.symm v, ?_, ?_⟩
  · intro V a
    have h := E.apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at h
    have h' := (NatTrans.congr_app h (op (Opens.comap D.inclusion.hom V))).trans (hv V)
    exact ConcreteCategory.congr_hom h' a
  · intro u hu
    apply E.injective
    rw [E.apply_symm_apply]
    have ht : (E u).app (op U) = gamma := by
      rw [Adjunction.homEquiv_unit]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact hu ⊤ a
    apply NatTrans.ext
    funext O
    have hn := (E u).naturality (r O.unop)
    have hn' : (E u).app O = (E u).app (op U) ≫ B.obj.map (r O.unop) := by
      change 𝟙 (ModuleCat.of R R) ≫ (E u).app O =
        (E u).app (op U) ≫ B.obj.map (r O.unop) at hn
      exact (Category.id_comp _).symm.trans hn
    exact hn'.trans (congrArg (fun t => t ≫ B.obj.map (r O.unop)) ht)

def inverseImageConstant (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) := Classical.choose (exists_inverseImageConstant R D)

def puncturedConstantAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    constantComplex ℂ X.space ⟶ (puncturedPlus D).obj :=
  holomorphicConstantAugmentation X ≫ ordinaryToLog D ≫ logInclusion D

def inverseImageConstantDegreeZero {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    (constantComplex ℂ (TopCat.of D.openComplement)).X 0 ⟶
      (inverseImageComplex ℂ D.inclusion (constantComplex ℂ X.space)).X 0 :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) 0
    (constantSheaf ℂ (TopCat.of D.openComplement))).hom ≫
  inverseImageConstant ℂ D ≫
  (TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion).map
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ X.space)).inv

def inverseImageComplexMap (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    {C E : CochainComplex (ModuleSheaf R T) ℤ} (u : C ⟶ E) :
    inverseImageComplex R f C ⟶ inverseImageComplex R f E :=
  CochainComplex.ofHom (fun n => (TopCat.Sheaf.pullback (ModuleCat R) f).map (u.f n)) (by
    intro n
    simpa only [inverseImageComplex, CochainComplex.of_d, Functor.map_comp] using
      ((TopCat.Sheaf.pullback (ModuleCat R) f).congr_map (u.comm n (n+1))))

def pulledPuncturedConstantAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    inverseImageComplex ℂ D.inclusion (constantComplex ℂ X.space) ⟶
      (openHolomorphicDeRhamPlus D).obj :=
  inverseImageComplexMap ℂ D.inclusion (puncturedConstantAugmentation D)

theorem exists_openConstantAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! a : constantComplex ℂ (TopCat.of D.openComplement) ⟶
      (openHolomorphicDeRhamPlus D).obj,
      a.f 0 = inverseImageConstantDegreeZero D ≫
        (pulledPuncturedConstantAugmentation D).f 0 := by
  let C := (openHolomorphicDeRhamPlus D).obj
  let u := inverseImageConstantDegreeZero D ≫ (pulledPuncturedConstantAugmentation D).f 0
  have hz : (inverseImageComplex ℂ D.inclusion (constantComplex ℂ X.space)).d 0 1 = 0 := by
    let F := TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion
    let K := constantComplex ℂ X.space
    change CochainComplex.of.d (fun n : ℤ => F.obj (K.X n))
      (fun n => F.map (K.d n (n+1))) (0 : ℤ) ((0 : ℤ)+1) = 0
    refine (CochainComplex.of_d _ _ (0 : ℤ)).trans ?_
    change (TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion).map
      (0 : (constantComplex ℂ X.space).X 0 ⟶ (constantComplex ℂ X.space).X 1) = 0
    exact (TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion).map_zero _ _
  have hu : u ≫ C.d 0 1 = 0 := by
    dsimp only [u,C]
    rw [Category.assoc,(pulledPuncturedConstantAugmentation D).comm 0 1,hz,zero_comp,comp_zero]
  exact ClosedSingleDegreeChainMap.exists_map (constantSheaf ℂ (TopCat.of D.openComplement)) C u hu


def openConstantAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_openConstantAugmentation D)

theorem openConstantAugmentation_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (openConstantAugmentation D) := by sorry

def openInjectiveAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    (openHolomorphicDeRhamPlus D).obj ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D) := by
  let C := openHolomorphicDeRhamPlus D
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound ℂ (TopCat.of D.openComplement) C) := by
    exact Classical.choose_spec C.property
  exact nativeComplexInjectiveReplacementι ℂ (TopCat.of D.openComplement) C.obj
    (nativePlusLowerBound ℂ (TopCat.of D.openComplement) C)

/-- A genuine comparison lift into a K-injective replacement, constrained by
the actual constant augmentation. Different lifts are homotopic. -/
theorem exists_openGodementLift {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ g : extendNat (godementConstantNat ℂ (TopCat.of D.openComplement)) ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D),
      godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ g =
        openConstantAugmentation D ≫ openInjectiveAugmentation D :=
  by
    exact CodexAIGC.GodementComparisonLift.exists_lift ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D)
      (openConstantAugmentation D ≫ openInjectiveAugmentation D)

def openGodementLift {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_openGodementLift D)

theorem openGodementLift_unique_up_to_homotopy {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X)
    (g h : extendNat (godementConstantNat ℂ (TopCat.of D.openComplement)) ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D))
    (hg : godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ g =
      openConstantAugmentation D ≫ openInjectiveAugmentation D)
    (hh : godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ h =
      openConstantAugmentation D ≫ openInjectiveAugmentation D) :
    Nonempty (Homotopy g h) := by
  letI : HasDerivedCategory (ModuleSheaf ℂ (TopCat.of D.openComplement)) :=
    HasDerivedCategory.standard _
  letI : QuasiIso (godementConstantAugmentation ℂ (TopCat.of D.openComplement)) :=
    constantsToGodement_quasiIso ℂ (TopCat.of D.openComplement)
  letI : (openHolomorphicDeRhamPlus D).obj.IsStrictlyGE
      (nativePlusLowerBound ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D)) :=
    nativePlusLowerBound_isStrictlyGE ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D)
  letI : (nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D)).IsKInjective :=
    nativeComplexInjectiveReplacement_isKInjective ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D).obj
        (nativePlusLowerBound ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D))
  exact KInjectiveLift.homotopy_unique (godementConstantAugmentation ℂ (TopCat.of D.openComplement))
    g h (Homotopy.ofEq (hg.trans hh.symm))


theorem derivedOpenDeRham_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (derivedDirectImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D)).IsStrictlyGE n :=
  by exact derivedDirectImage_bounded ℂ D.inclusion (openHolomorphicDeRhamPlus D)

def derivedOpenDeRhamPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨derivedDirectImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D),
    derivedOpenDeRham_bounded D⟩

def godementToDerivedOpen {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    godementDirectImagePlus ℂ D ⟶ derivedOpenDeRhamPlus D :=
  ⟨directImageComplexMap ℂ D.inclusion (openGodementLift D)⟩

def puncturedAdjunctionUnit {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    (puncturedPlus D).obj ⟶
      directImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D).obj :=
  CochainComplex.ofHom (fun n =>
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.app
      ((puncturedPlus D).obj.X n)) (by
        intro n
        simpa only [directImageComplex, inverseImageComplex, openHolomorphicDeRhamPlus,
          inverseImagePlus, CochainComplex.of_d, Functor.comp_map, Functor.id_map] using
          ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.naturality
            ((puncturedPlus D).obj.d n (n+1))).symm)

def puncturedToDerivedOpen {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    puncturedPlus D ⟶ derivedOpenDeRhamPlus D :=
  ⟨puncturedAdjunctionUnit D ≫ directImageToDerived ℂ D.inclusion (openHolomorphicDeRhamPlus D)⟩

def logToPunctured {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    logarithmicPlus D ⟶ puncturedPlus D := ⟨logInclusion D⟩

theorem godementToDerivedOpen_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (godementToDerivedOpen D).hom := by sorry

theorem puncturedToDerivedOpen_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (puncturedToDerivedOpen D).hom := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
