import CodexAIGCGodementComparisonLift
import CodexAIGCClosedSingleDegreeChainMap
import CodexAIGCPetersSteenbrinkCh04Sec04Infinity
import CodexAIGCKoszulZeroUnit
import CodexAIGCKoszulOpenInfinity
import CodexAIGCOpenAugmentationFactor
import CodexAIGCFieldGodementInjective
import CodexAIGCDirectImageCochainFunctor

/-! Corollary 4.17: the actual rational derived zigzag and equality of the
rational structure and shifted weight filtration on ordinary cohomology. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison

private def koszulConstantsPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    (Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ koszulTermPresheaf D 0 0 where
  app V := ModuleCat.ofHom
    (LinearMap.toSpanSingleton ℚ _ (koszulPureTensor D 0 0 V.unop Fin.elim0 Fin.elim0))
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ℚ at r
    let h : W.unop ≤ V.unop := leOfHom f.unop
    let L := Classical.choose (exists_koszulRawRestriction D 0 0 h)
    change r • koszulPureTensor D 0 0 W.unop Fin.elim0 Fin.elim0 =
      L (r • koszulPureTensor D 0 0 V.unop Fin.elim0 Fin.elim0)
    rw [map_smul]
    have hL := (Classical.choose_spec (exists_koszulRawRestriction D 0 0 h)).1
      Fin.elim0 Fin.elim0
    have he : L (koszulPureTensor D 0 0 V.unop Fin.elim0 Fin.elim0) =
        koszulPureTensor D 0 0 W.unop Fin.elim0 Fin.elim0 := by
      refine hL.trans ?_
      congr 1 <;> exact Subsingleton.elim _ _
    rw [he]

theorem exists_koszulInfinityConstantUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! u : constantComplex ℚ X.space ⟶ koszulInfinity D,
      ∀ (V : Opens X.space) (r : ℚ),
        ((((HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (constantSheaf ℚ X.space)).inv ≫ u.f 0).hom.app (op V)).hom
            (((constantSectionUnit ℚ X.space).app (op V)).hom r)) =
        (((koszulToInfinity D 0).f 0).hom.app (op V)).hom
          (((((koszulModel D 0).complex.extendXIso ComplexShape.embeddingUpNat
            (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv.hom.app
              (op V)).hom
                (r • (koszulModel D 0).toKoszulTerms.pure 0 (by omega) V
                  Fin.elim0 Fin.elim0))) := by
  let V₀ := (Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℚ ℚ)
  let Y := koszulTermSheaf D 0 0
  let M := constantSheaf ℚ X.space
  let E := (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℚ)).homEquiv V₀ Y
  let P := koszulConstantsPresheaf D ≫ koszulTermUnit D 0 0
  let l : M ⟶ Y := E.symm P
  have hl : constantSectionUnit ℚ X.space ≫ l.hom = P := by
    have h : E l = P := E.apply_symm_apply P
    change ((sheafificationAdjunction (Opens.grothendieckTopology X.space)
      (ModuleCat ℚ)).homEquiv V₀ Y) l = P at h
    rw [Adjunction.homEquiv_unit] at h
    exact h
  let s := HomologicalComplex.singleObjXSelf (.up ℤ) 0 M
  let K := (koszulModel D 0).complex
  let C := koszulComplex D 0
  let w := koszulToInfinity D 0
  let a := (koszulModel D 0).termIso 0 (by omega)
  let b := K.extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  let g : Y ⟶ C.X 0 := a.inv ≫ b.inv
  let u₀ := s.hom ≫ l ≫ g ≫ w.f 0
  have h1 : IsZero (C.X 1) :=
    ((koszulModel D 0).above 1 (by omega)).of_iso
      (K.extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f 1 = (1 : ℤ) from rfl))
  have hz : C.d 0 1 = 0 := h1.eq_of_tgt _ _
  have hu₀ : u₀ ≫ (koszulInfinity D).d 0 1 = 0 := by
    dsimp only [u₀]
    simp only [Category.assoc]
    rw [w.comm 0 1]
    simp only [show (koszulComplex D 0).d 0 1 = 0 from hz, zero_comp, comp_zero]
  obtain ⟨u, hu, unique⟩ := ClosedSingleDegreeChainMap.exists_map M (koszulInfinity D) u₀ hu₀
  have hPu : constantSectionUnit ℚ X.space ≫ (s.inv ≫ u.f 0).hom =
      P ≫ (g ≫ w.f 0).hom := by
    have hEq : s.inv ≫ u.f 0 = l ≫ g ≫ w.f 0 := by
      rw [hu]
      simp only [u₀, Iso.inv_hom_id_assoc]
    rw [hEq]
    change constantSectionUnit ℚ X.space ≫ (l.hom ≫ (g ≫ w.f 0).hom) = _
    rw [← Category.assoc, hl]
  have result (V : Opens X.space) (r : ℚ) :
      ((((s.inv ≫ u.f 0).hom.app (op V)).hom)
        (((constantSectionUnit ℚ X.space).app (op V)).hom r)) =
      (((w.f 0).hom.app (op V)).hom
        ((b.inv.hom.app (op V)).hom
          (r • (koszulModel D 0).toKoszulTerms.pure 0 (by omega) V Fin.elim0 Fin.elim0))) := by
    have hr := ConcreteCategory.congr_hom (NatTrans.congr_app hPu (op V)) r
    change (((s.inv ≫ u.f 0).hom.app (op V)).hom)
      (((constantSectionUnit ℚ X.space).app (op V)).hom r) =
      (((w.f 0).hom.app (op V)).hom
      ((b.inv.hom.app (op V)).hom
        ((a.inv.hom.app (op V)).hom
          (((koszulTermUnit D 0 0).app (op V)).hom
            (r • koszulPureTensor D 0 0 V Fin.elim0 Fin.elim0))))) at hr
    simpa only [map_smul, KoszulTerms.pure] using! hr
  refine ⟨u, result, ?_⟩
  intro u' hu'
  have heq : s.inv ≫ u'.f 0 = s.inv ≫ u.f 0 := by
    let F := (sheafificationAdjunction (Opens.grothendieckTopology X.space)
      (ModuleCat ℚ)).homEquiv V₀ ((koszulInfinity D).X 0)
    apply F.injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact (hu' V.unop r).trans (result V.unop r).symm
  exact unique u' (((cancel_epi s.inv).1 heq).trans hu)

def koszulInfinityConstantUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_koszulInfinityConstantUnit D)

def openKoszulInfinityPlus {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  inverseImagePlus ℚ D.inclusion (koszulInfinityPlus D)

theorem exists_openKoszulConstantUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! u : constantComplex ℚ (TopCat.of D.openComplement) ⟶ (openKoszulInfinityPlus D).obj,
      u.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (constantSheaf ℚ (TopCat.of D.openComplement))).hom ≫
        inverseImageConstant ℚ D ≫
        (TopCat.Sheaf.pullback (ModuleCat ℚ) D.inclusion).map
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (constantSheaf ℚ X.space)).inv ≫
        (inverseImageComplexMap ℚ D.inclusion (koszulInfinityConstantUnit D)).f 0 :=
  by
  let S := TopCat.of D.openComplement
  let F := TopCat.Sheaf.pullback (ModuleCat ℚ) D.inclusion
  let A := constantComplex ℚ X.space
  let B := inverseImageComplex ℚ D.inclusion A
  let K := inverseImageComplex ℚ D.inclusion (koszulInfinity D)
  let f : B ⟶ K := inverseImageComplexMap ℚ D.inclusion (koszulInfinityConstantUnit D)
  let s := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf ℚ S)).hom ≫
    inverseImageConstant ℚ D ≫
    F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf ℚ X.space)).inv
  have hz : B.d 0 1 = 0 := by
    change CochainComplex.of.d (fun n : ℤ => F.obj (A.X n))
      (fun n => F.map (A.d n (n+1))) (0 : ℤ) ((0 : ℤ)+1) = 0
    refine (CochainComplex.of_d _ _ (0 : ℤ)).trans ?_
    change F.map (0 : A.X 0 ⟶ A.X 1) = 0
    exact F.map_zero _ _
  apply ClosedSingleDegreeChainMap.exists_map (constantSheaf ℚ S) K (s ≫ f.f 0)
  change (s ≫ f.f 0) ≫ (K.d 0 1) = 0
  rw [Category.assoc, f.comm 0 1, hz, zero_comp, comp_zero]

def openKoszulConstantUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_openKoszulConstantUnit D)

theorem openKoszulConstantUnit_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (openKoszulConstantUnit D) := by
  obtain ⟨u, hu, hu₀⟩ := CodexAIGC.KoszulZeroUnit.exists_stage_iso D (koszulConstantsPresheaf D) (fun _ => rfl)
  let a := koszulToInfinity D 0
  have hs : koszulInfinityConstantUnit D = u ≫ a := by
    symm
    apply (Classical.choose_spec (exists_koszulInfinityConstantUnit D)).2
    intro V r
    rw [HomologicalComplex.comp_f, ← Category.assoc]
    exact congrArg (fun z => ((a.f 0).hom.app (op V)).hom z) (hu₀ V r)
  obtain ⟨s, hS, hS₀⟩ := CodexAIGC.OpenAugmentationFactor.exists_constant_complex_iso D ℚ
  have hcomp : inverseImageComplexMap ℚ D.inclusion (u ≫ a) =
      inverseImageComplexMap ℚ D.inclusion u ≫ inverseImageComplexMap ℚ D.inclusion a := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (TopCat.Sheaf.pullback (ModuleCat ℚ) D.inclusion).map_comp (u.f n) (a.f n)
  have hfactor : openKoszulConstantUnit D = s ≫
      inverseImageComplexMap ℚ D.inclusion u ≫ inverseImageComplexMap ℚ D.inclusion a := by
    symm
    apply (Classical.choose_spec (exists_openKoszulConstantUnit D)).2
    rw [HomologicalComplex.comp_f, hS₀, hs, hcomp, HomologicalComplex.comp_f]
    simp only [Category.assoc]
  letI := hu
  letI := hS
  letI := CodexAIGC.InverseImageHomology.map_quasiIso ℚ D.inclusion u
  letI : QuasiIso (inverseImageComplexMap ℚ D.inclusion a) :=
    CodexAIGC.KoszulOpenInfinity.stage_zero_quasiIso D
  rw [hfactor]
  infer_instance

def derivedOpenKoszulPlus {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  derivedDirectImagePlus ℚ D.inclusion (openKoszulInfinityPlus D)

def koszulDirectAdjunctionUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    koszulInfinity D ⟶
      directImageComplex ℚ D.inclusion (openKoszulInfinityPlus D).obj :=
  CochainComplex.ofHom (fun n =>
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℚ) D.inclusion).unit.app
      ((koszulInfinity D).X n)) (by
    intro n
    simpa only [directImageComplex, inverseImageComplex, openKoszulInfinityPlus,
      inverseImagePlus, koszulInfinityPlus, CochainComplex.of_d, Functor.comp_map, Functor.id_map] using
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℚ) D.inclusion).unit.naturality
        ((koszulInfinity D).d n (n+1))).symm)

def koszulDerivedAdjunction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    koszulInfinityPlus D ⟶ derivedOpenKoszulPlus D :=
  ⟨koszulDirectAdjunctionUnit D ≫
    directImageToDerived ℚ D.inclusion (openKoszulInfinityPlus D)⟩

theorem koszulDerivedAdjunction_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (koszulDerivedAdjunction D).hom := by sorry

theorem exists_openGodementKoszulLift {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ g : extendNat (godementConstantNat ℚ (TopCat.of D.openComplement)) ⟶
      nativePlusInjectiveComplex ℚ (TopCat.of D.openComplement) (openKoszulInfinityPlus D),
      godementConstantAugmentation ℚ (TopCat.of D.openComplement) ≫ g =
        openKoszulConstantUnit D ≫
          injectiveAugmentation ℚ (TopCat.of D.openComplement) (openKoszulInfinityPlus D) :=
  by
    exact CodexAIGC.GodementComparisonLift.exists_lift ℚ (TopCat.of D.openComplement)
      (openKoszulInfinityPlus D) (openKoszulConstantUnit D ≫
        injectiveAugmentation ℚ (TopCat.of D.openComplement) (openKoszulInfinityPlus D))

def godementToDerivedKoszul {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    godementDirectImagePlus ℚ D ⟶ derivedOpenKoszulPlus D :=
  ⟨directImageComplexMap ℚ D.inclusion
    (Classical.choose (exists_openGodementKoszulLift D))⟩

theorem godementToDerivedKoszul_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (godementToDerivedKoszul D).hom := by
  let S := TopCat.of D.openComplement
  let C := openKoszulInfinityPlus D
  let n := nativePlusLowerBound ℚ S C
  let g := Classical.choose (exists_openGodementKoszulLift D)
  letI : C.obj.IsStrictlyGE n := nativePlusLowerBound_isStrictlyGE ℚ S C
  letI : (extendNat (godementConstantNat ℚ S)).IsKInjective :=
    CodexAIGC.FieldGodementInjective.isKInjective ℚ S (constantSheaf ℚ S)
  letI : (nativePlusInjectiveComplex ℚ S C).IsKInjective :=
    nativeComplexInjectiveReplacement_isKInjective ℚ S C.obj n
  letI : QuasiIso (godementConstantAugmentation ℚ S) := constantsToGodement_quasiIso ℚ S
  letI : QuasiIso (openKoszulConstantUnit D) := openKoszulConstantUnit_quasiIso D
  letI : QuasiIso (injectiveAugmentation ℚ S C) :=
    nativeComplexInjectiveReplacementι_quasiIso ℚ S C.obj n
  letI : QuasiIso (godementConstantAugmentation ℚ S ≫ g) := by
    rw [show godementConstantAugmentation ℚ S ≫ g =
      openKoszulConstantUnit D ≫ injectiveAugmentation ℚ S C from
        Classical.choose_spec (exists_openGodementKoszulLift D)]
    infer_instance
  letI : QuasiIso g := quasiIso_of_comp_left (godementConstantAugmentation ℚ S) g
  exact CodexAIGC.DirectImageCochainFunctor.map_quasiIso ℚ D.inclusion g

theorem koszulDerivedHyper_isIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    IsIso ((hypercohomologyComparisonFunctor X.space ℚ k).map
      (koszulDerivedAdjunction D)) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℚ X.space)
  let a := koszulDerivedAdjunction D
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a (koszulDerivedAdjunction_quasiIso D)
  change IsIso ((nativeHypercohomologyFunctor ℚ X.space k).map (W.Q.map a))
  infer_instance

theorem godementDerivedKoszulHyper_isIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    IsIso ((hypercohomologyComparisonFunctor X.space ℚ k).map
      (godementToDerivedKoszul D)) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℚ X.space)
  let a := godementToDerivedKoszul D
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a (godementToDerivedKoszul_quasiIso D)
  change IsIso ((nativeHypercohomologyFunctor ℚ X.space k).map (W.Q.map a))
  infer_instance

/-- Fixed by the genuine derived adjunction and constant augmentation zigzag. -/
def koszulInfinityRationalIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    (hypercohomologyComparisonFunctor X.space ℚ k).obj (koszulInfinityPlus D) ≅
      ordinaryCohomology ℚ (TopCat.of D.openComplement) k := by
  letI := koszulDerivedHyper_isIso D k
  letI := godementDerivedKoszulHyper_isIso D k
  exact asIso ((hypercohomologyComparisonFunctor X.space ℚ k).map
    (koszulDerivedAdjunction D)) ≪≫
    (asIso ((hypercohomologyComparisonFunctor X.space ℚ k).map
      (godementToDerivedKoszul D))).symm ≪≫ godementOpenCohomologyIso ℚ D k

def koszulInfinityLogComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    SourceLinearSheafComparison X.space (algebraMap ℚ ℂ)
      (koszulInfinityPlus D) (logarithmicPlus D) where
  intermediate := restrictPlus X.space (algebraMap ℚ ℂ) (logarithmicPlus D)
  first := ⟨koszulInfinityPhi D⟩
  shape := .nil
  tail := .nil _

def koszulInfinityLogMate {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    ℂ ⊗[ℚ] hypercohomology ℚ X.space (koszulInfinityPlus D) k →ₗ[ℂ]
      hypercohomology ℂ X.space (logarithmicPlus D) k :=
  (sourceLinearSheafHypercohomologyMate X.space (algebraMap ℚ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
    (koszulInfinityLogComparison D) k).hom.comp
      (NativeScalarExtension.tensorEquiv (S := ℂ)
        (hypercohomology ℚ X.space (koszulInfinityPlus D) k)).symm.toLinearMap

/-- Corollary 4.17: equality of the actual rational structures, expressed by
commutativity of the canonically normalized complex comparison maps. -/
theorem corollary_4_17_rational {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    koszulInfinityLogMate C.divisor.analytic k =
      (rationalLogComparison C k).toLinearMap.comp
        (((godementOpenCohomologyIso ℚ C.divisor.analytic k).inv.hom.comp
          (koszulInfinityRationalIso C.divisor.analytic k).hom.hom).baseChange ℂ) := by sorry

/-- The same MHS weight on H^k uses W_(m-k) of K_infinity, not W_m. -/
theorem corollary_4_17_weight {U : SmoothVariety}
    (C : GoodCompactification U) (k m : ℤ) :
    (hypercohomologyImage (koszulInfinityPlus C.divisor.analytic)
      ((koszulInfinityWeight C.divisor.analytic).step (m-k)) k).map
        (koszulInfinityRationalIso C.divisor.analytic k).hom.hom =
          (cohomologyMHS C k).weight.step m := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
