import CodexAIGCPetersSteenbrinkCh04Sec03Comparison
import CodexAIGCPetersSteenbrinkCh04CohomologyComparison
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomologyCore
import CodexAIGCMapExtendNat
import CodexAIGCStrictInjectiveLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.LogarithmicDerivedComparison

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
  DirectImageCochainFunctor

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def chosenResolution :=
  nativeInjectiveResolution ℂ (TopCat.of D.openComplement)
    (constantSheaf ℂ (TopCat.of D.openComplement))

private def modelIso :
    directImageComplex ℂ D.inclusion (extendNat (chosenResolution D).cocomplex) ≅
      (derivedDirectImageConstantPlus ℂ D.inclusion).obj := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion
  let I := chosenResolution D
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).isRightAdjoint
  let e : (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ≅
      derivedDirectImageConstantNat ℂ D.inclusion :=
    Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j h
      have h' : i + 1 = j := h
      subst j
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp,
        Functor.mapHomologicalComplex_obj_d, derivedDirectImageConstantNat, CochainComplex.of_d]
      rfl)
  exact nativeIso ℂ D.inclusion _ ≪≫ (MapExtendNat.iso F).app I.cocomplex ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso e

set_option maxHeartbeats 1400000 in
/-- The chosen injective resolution and the original Godement resolution
give the same derived direct image of the constant sheaf. -/
theorem constantComparison :
    Nonempty ((CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj
        (derivedDirectImageConstantPlus ℂ D.inclusion) ≅
      (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj
        (godementDirectImagePlus ℂ D)) := by
  let S := TopCat.of D.openComplement
  let I := chosenResolution D
  let J : CochainComplex.Plus (ModuleSheaf ℂ S) :=
    ⟨extendNat I.cocomplex, ⟨0, inferInstanceAs
      (CochainComplex.IsStrictlyGE (I.cocomplex.extend ComplexShape.embeddingUpNat) 0)⟩⟩
  let e := extendSingleIso ComplexShape.embeddingUpNat (constantSheaf ℂ S) 0 0 rfl
  let u : constantComplex ℂ S ⟶ J.obj :=
    e.inv ≫ extendMap I.ι ComplexShape.embeddingUpNat
  letI : QuasiIso u := by
    dsimp only [u]
    infer_instance
  letI (n : ℤ) : Injective (J.obj.X n) := by
    by_cases hn : 0 ≤ n
    · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact Injective.of_iso
        (I.cocomplex.extendXIso ComplexShape.embeddingUpNat (rfl :
          ComplexShape.embeddingUpNat.f p = (p : ℤ))).symm (I.injective p)
    · letI : J.obj.IsStrictlyGE 0 := inferInstanceAs
        (CochainComplex.IsStrictlyGE (I.cocomplex.extend ComplexShape.embeddingUpNat) 0)
      exact (J.obj.isZero_of_isStrictlyGE 0 n (by omega)).injective
  letI : J.obj.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (I.cocomplex.extend ComplexShape.embeddingUpNat))
  letI : (godementConstantPlus ℂ S).obj.IsKInjective :=
    FieldGodementInjective.isKInjective ℂ S (constantSheaf ℂ S)
  let a := constantsToGodementPlus ℂ S
  letI : Mono a.hom := GodementConstantMono.mono ℂ S
  letI : Mono a := (CochainComplex.Plus.mono_iff a).mpr inferInstance
  letI : QuasiIso a.hom := constantsToGodement_quasiIso ℂ S
  let u' : constantPlus ℂ S ⟶ J := ObjectProperty.homMk u
  obtain ⟨g,hg⟩ := StrictInjectiveLift.exists_lift a u'
  letI : QuasiIso (a.hom ≫ g.hom) := by
    change QuasiIso (a ≫ g).hom
    rw [hg]
    exact inferInstanceAs (QuasiIso u)
  letI : QuasiIso g.hom := quasiIso_of_comp_left a.hom g.hom
  letI : QuasiIso (directImageComplexMap ℂ D.inclusion g.hom) :=
    DirectImageCochainFunctor.map_quasiIso ℂ D.inclusion g.hom
  let v : godementDirectImagePlus ℂ D ⟶ derivedDirectImageConstantPlus ℂ D.inclusion :=
    ObjectProperty.homMk (directImageComplexMap ℂ D.inclusion g.hom ≫ (modelIso D).hom)
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)
  let hv : W v := inferInstanceAs
    (QuasiIso (directImageComplexMap ℂ D.inclusion g.hom ≫ (modelIso D).hom))
  letI : IsIso (W.Q.map v) := Localization.inverts W.Q W v hv
  exact ⟨(asIso (W.Q.map v)).symm⟩

private def godementLogIso (hLog : QuasiIso (logInclusion D))
    (hOpen : QuasiIso (puncturedToDerivedOpen D).hom) :
    (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj
      (godementDirectImagePlus ℂ D) ≅
    (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj (logarithmicPlus D) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)
  let a := godementToDerivedOpen D
  let b := puncturedToDerivedOpen D
  let c := logToPunctured D
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a (godementToDerivedOpen_quasiIso D)
  letI : IsIso (W.Q.map b) := Localization.inverts W.Q W b hOpen
  letI : IsIso (W.Q.map c) := Localization.inverts W.Q W c hLog
  exact asIso (W.Q.map a) ≪≫ (asIso (W.Q.map b)).symm ≪≫ (asIso (W.Q.map c)).symm

/-- The original derived assertion of Proposition 4.3 follows from the
two canonical quasi-isomorphisms on the punctured complex. -/
theorem logarithmicComparison (hLog : QuasiIso (logInclusion D))
    (hOpen : QuasiIso (puncturedToDerivedOpen D).hom) :
    Nonempty ((CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj
        (derivedDirectImageConstantPlus ℂ D.inclusion) ≅
      (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj (logarithmicPlus D)) :=
  ⟨Classical.choice (constantComparison D) ≪≫ godementLogIso D hLog hOpen⟩

/-- The complex comparison in IV.2(1), through the specified complement homeomorphism. -/
theorem varietyComparison {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ)
    (hLog : QuasiIso (logInclusion C.divisor.analytic))
    (hOpen : QuasiIso (puncturedToDerivedOpen C.divisor.analytic).hom) :
    Nonempty (ordinaryCohomology ℂ U.analytic.space k ≃ₗ[ℂ]
      hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k) := by
  let e := godementOpenCohomologyIso ℂ C.divisor.analytic k ≪≫
    homeomorphismCohomologyIso ℂ C.complementEquiv k
  let h := (nativeHypercohomologyFunctor ℂ C.ambient.analytic.space k).mapIso
    (godementLogIso C.divisor.analytic hLog hOpen)
  exact ⟨(e.symm ≪≫ h).toLinearEquiv⟩

#print axioms constantComparison
#print axioms logarithmicComparison
#print axioms varietyComparison

end CodexAIGC.LogarithmicDerivedComparison
