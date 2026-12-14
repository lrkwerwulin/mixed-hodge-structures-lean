import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeGlobalSectionsScalarComparison
import CodexAIGCNativeGodementObjectComputation
import CodexAIGCNativeGodementAugmentationNaturality
import CodexAIGCGodementPushAcyclic

/-! Canonical derived-global-sections comparison for j_* Godement constants.
All maps are built from actual augmentations and the whole-section adjunction
isomorphism, so later MHSs are not transported through arbitrary vector isomorphisms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

def globalPushforwardIso (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (A : ModuleSheaf R S) :
    (nativeGlobalSections R T).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≅
      (nativeGlobalSections R S).obj A :=
  (globalSectionsWholeIso T R).app ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≪≫
  (eqToIso (by
    change A.obj.obj (op ((Opens.map f).obj ⊤)) = A.obj.obj (op ⊤)
    congr 2)) ≪≫
  ((globalSectionsWholeIso S R).app A).symm

def globalPushforwardComplexIso (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex (ModuleSheaf R S) ℤ) :
    (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).obj
      (directImageComplex R f C)) ≅
    (((nativeGlobalSections R S).mapHomologicalComplex (.up ℤ)).obj C) :=
  Hom.isoOfComponents (fun n => globalPushforwardIso R f (C.X n)) (by
    intro i j hij
    have hj : i+1 = j := hij
    subst j
    have hT := (globalSectionsWholeIso T R).hom.naturality
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (C.d i (i+1)))
    have hS := (globalSectionsWholeIso S R).inv.naturality (C.d i (i+1))
    symm
    simp only [Functor.mapHomologicalComplex_obj_d, directImageComplex, CochainComplex.of_d]
    change (nativeGlobalSections R T).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (C.d i (i+1))) ≫
        ((globalSectionsWholeIso T R).hom.app _ ≫ (globalSectionsWholeIso S R).inv.app _) =
      ((globalSectionsWholeIso T R).hom.app _ ≫ (globalSectionsWholeIso S R).inv.app _) ≫
        (nativeGlobalSections R S).map (C.d i (i+1))
    rw [← Category.assoc, hT, Category.assoc]
    have hS' : (wholeSections T R).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (C.d i (i+1))) ≫
        (globalSectionsWholeIso S R).inv.app (C.X (i+1)) =
      (globalSectionsWholeIso S R).inv.app (C.X i) ≫
        (nativeGlobalSections R S).map (C.d i (i+1)) := hS
    exact (congrArg (fun u :
      (wholeSections T R).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X i)) ⟶
        (nativeGlobalSections R S).obj (C.X (i+1)) =>
      (globalSectionsWholeIso T R).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X i)) ≫ u) hS').trans
      (Category.assoc
        ((globalSectionsWholeIso T R).hom.app
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X i)))
        ((globalSectionsWholeIso S R).inv.app (C.X i))
        ((nativeGlobalSections R S).map (C.d i (i+1)))).symm)

theorem godementConstant_bounded (R : Type) [CommRing R] (T : TopCat) :
    ∃ n : ℤ, (extendNat (godementConstantNat R T)).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((godementConstantNat R T).extend ComplexShape.embeddingUpNat) 0)⟩

def godementConstantPlus (R : Type) [CommRing R] (T : TopCat) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨extendNat (godementConstantNat R T), godementConstant_bounded R T⟩

def constantsToGodementPlus (R : Type) [CommRing R] (T : TopCat) :
    constantPlus R T ⟶ godementConstantPlus R T := ⟨godementConstantAugmentation R T⟩

theorem constantsToGodement_quasiIso (R : Type) [CommRing R] (T : TopCat) :
    QuasiIso (constantsToGodementPlus R T).hom := by
  let M := constantSheaf R T
  let K := godementConstantNat R T
  let e := HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 (0 : ℤ) rfl
  let a := HomologicalComplex.extendMap (NativeGodement.resolutionAugmentation R T M)
    ComplexShape.embeddingUpNat
  let v : constantComplex R T ⟶ extendNat K := e.inv ≫ a
  have hv : v.f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
        (NativeGodement.augmentation R T).app M ≫
          (K.extendXIso ComplexShape.embeddingUpNat
            (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv := by
    simp only [v, e, a, HomologicalComplex.comp_f,
      HomologicalComplex.extendSingleIso_inv_f,
      HomologicalComplex.extendMap_f _ _
        (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl),
      NativeGodement.resolutionAugmentation_f_zero,
      Category.assoc, Iso.inv_hom_id_assoc] <;>
      simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
        CochainComplex.single₀, K, godementConstantNat, Category.assoc]
    let E := (HomologicalComplex.single (ModuleSheaf R T) (.up ℕ) 0).obj M
    let s := E.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    let k := K.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    change 𝟙 M ≫ s.inv ≫ s.hom ≫ (NativeGodement.augmentation R T).app M ≫ k.inv =
      (NativeGodement.augmentation R T).app M ≫ k.inv
    simp only [Category.id_comp, Iso.inv_hom_id_assoc]
  have he : godementConstantAugmentation R T = v :=
    ((Classical.choose_spec (exists_godementConstantAugmentation R T)).2 v hv).symm
  change QuasiIso (godementConstantAugmentation R T)
  rw [he]
  letI : QuasiIso (NativeGodement.resolutionAugmentation R T M) :=
    NativeGodement.resolutionAugmentation_quasiIso R T M
  letI : QuasiIso a := by dsimp [a]; infer_instance
  dsimp [v]
  infer_instance

theorem godementConstantTerm_acyclic (R : Type) [CommRing R] (T : TopCat) (n : ℤ) :
    NativeGlobalSectionsAcyclic R T ((godementConstantPlus R T).obj.X n) := by
  exact nativeGodementObjectTerm_acyclic R T (constantSheaf R T) n

theorem godementOpenDirectImageTerm_acyclic (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (n : ℤ) :
    NativeGlobalSectionsAcyclic R X.space ((godementDirectImagePlus R D).obj.X n) := by
  exact CodexAIGC.GodementPushAcyclic.objectTerm_acyclic R D.inclusion
    (constantSheaf R (TopCat.of D.openComplement)) n

def ordinaryToGodementHyperIso (R : Type) [CommRing R] (T : TopCat) (k : ℤ) :
    ordinaryCohomology R T k ≅ hypercohomology R T (godementConstantPlus R T) k := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R T)
  let a := constantsToGodementPlus R T
  letI : IsIso (W.Q.map a) :=
    Localization.inverts W.Q W a (constantsToGodement_quasiIso R T)
  exact (nativeHypercohomologyFunctor R T k).mapIso (asIso (W.Q.map a))

/-- Canonical identification used throughout IV.3--IV.5. -/
def godementOpenCohomologyIso (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    hypercohomology R X.space (godementDirectImagePlus R D) k ≅
      ordinaryCohomology R (TopCat.of D.openComplement) k :=
  nativeAcyclicHypercohomologyComputedIso R X.space (godementDirectImagePlus R D)
    (godementOpenDirectImageTerm_acyclic R D) k ≪≫
  (homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso
    (globalPushforwardComplexIso R D.inclusion
      (godementConstantPlus R (TopCat.of D.openComplement)).obj) ≪≫
  (nativeAcyclicHypercohomologyComputedIso R (TopCat.of D.openComplement)
    (godementConstantPlus R (TopCat.of D.openComplement))
      (godementConstantTerm_acyclic R (TopCat.of D.openComplement)) k).symm ≪≫
  (ordinaryToGodementHyperIso R (TopCat.of D.openComplement) k).symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
