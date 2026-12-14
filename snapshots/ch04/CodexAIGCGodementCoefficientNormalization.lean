import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCPetersSteenbrinkCh04CoefficientCohomology
import CodexAIGCNativeRestrictionGodementResolutionAugmentation
import CodexAIGCNativeGodementAugmentationNaturality

/-! The actual coefficient arrow on integer Godement complexes, with its
constant augmentation and the book's chosen direct-image normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.GodementCoefficientNormalization
open MixedHodge
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04

variable {R S : Type} [CommRing R] [CommRing S] (T : TopCat.{0}) (σ : R →+* S)

def coefficient : extendNat (godementConstantNat R T) ⟶
    (restrictComplex T σ).obj (extendNat (godementConstantNat S T)) := by
  let G := restrict T σ
  letI : G.Additive := restrict_additive T σ
  letI : G.PreservesZeroMorphisms := by infer_instance
  exact ExtendToFunctorMap.map G (godementConstantNat S T) ComplexShape.embeddingUpNat
    (godementCoefficientNat T σ)

theorem normalized (q : ℕ) :
    ((godementConstantNat R T).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).inv ≫
        (coefficient T σ).f q ≫ (restrict T σ).map
          ((godementConstantNat S T).extendXIso ComplexShape.embeddingUpNat
            (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).hom =
      (godementCoefficientNat T σ).f q := by
  exact ScalarDirectImageComplex.extension_normalized (restrict T σ)
    (godementConstantNat R T) (godementConstantNat S T) ComplexShape.embeddingUpNat
    (godementCoefficientNat T σ) q

theorem nat_augmentation :
    (NativeGodement.augmentation R T).app (constantSheaf R T) ≫
        (godementCoefficientNat T σ).f 0 =
      constantCoefficient T σ ≫
        (restrict T σ).map ((NativeGodement.augmentation S T).app (constantSheaf S T)) := by
  let G := restrict T σ
  let c := constantCoefficient T σ
  let i := restrictGodementResolutionIso T σ (constantSheaf S T)
  have hn : c ≫ (NativeGodement.augmentation R T).app (G.obj (constantSheaf S T)) =
      (NativeGodement.augmentation R T).app (constantSheaf R T) ≫
        ((NativeGodement.resolutionFunctor R T).map c).f 0 := by
    have h := congrArg (fun m => m.f 0)
      ((NativeGodement.resolutionAugmentationNat R T).naturality c)
    simp only [NativeGodement.resolutionAugmentationNat, HomologicalComplex.comp_f,
      CochainComplex.single₀_map_f_zero, NativeGodement.resolutionAugmentation_f_zero] at h
    exact h
  have hi : i.hom.f 0 ≫ i.inv.f 0 = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun m => m.f 0) i.hom_inv_id
  have hr := restrictGodementResolutionIso_degreeZero_unit T σ (constantSheaf S T)
  have hri : (NativeGodement.augmentation R T).app (G.obj (constantSheaf S T)) ≫
      i.inv.f 0 = G.map ((NativeGodement.augmentation S T).app (constantSheaf S T)) := by
    rw [← hr, Category.assoc, hi]
    exact Category.comp_id _
  change (NativeGodement.augmentation R T).app (constantSheaf R T) ≫
      (((NativeGodement.resolutionFunctor R T).map c).f 0 ≫ i.inv.f 0) = _
  calc
    _ = (c ≫ (NativeGodement.augmentation R T).app (G.obj (constantSheaf S T))) ≫
        i.inv.f 0 := by rw [hn, Category.assoc]
    _ = c ≫ G.map ((NativeGodement.augmentation S T).app (constantSheaf S T)) := by
      rw [Category.assoc, hri]

theorem augmentation_square :
    godementConstantAugmentation R T ≫ coefficient T σ =
      constantCoefficientComplex T σ ≫
        (restrictComplex T σ).map (godementConstantAugmentation S T) := by
  apply HomologicalComplex.from_single_hom_ext
  let G := restrict T σ
  let K := godementConstantNat R T
  let L := godementConstantNat S T
  let r := singleObjXSelf (.up ℤ) 0 (constantSheaf R T)
  let s := singleObjXSelf (.up ℤ) 0 (constantSheaf S T)
  let eK := K.extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  let eL := L.extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  have hm : eK.inv ≫ (coefficient T σ).f 0 =
      (godementCoefficientNat T σ).f 0 ≫ G.map eL.inv := by
    apply (cancel_mono (G.map eL.hom)).mp
    simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id]
    exact normalized T σ 0
  have hS : G.map s.inv ≫ G.map s.hom = 𝟙 _ := by
    rw [← G.map_comp, s.inv_hom_id, G.map_id]
  have hR := (Classical.choose_spec (exists_godementConstantAugmentation R T)).1
  have hL := (Classical.choose_spec (exists_godementConstantAugmentation S T)).1
  have hC := (Classical.choose_spec (exists_constantCoefficientComplex T σ)).1
  change (godementConstantAugmentation R T).f 0 = r.hom ≫
    (NativeGodement.augmentation R T).app (constantSheaf R T) ≫ eK.inv at hR
  change (godementConstantAugmentation S T).f 0 = s.hom ≫
    (NativeGodement.augmentation S T).app (constantSheaf S T) ≫ eL.inv at hL
  change (constantCoefficientComplex T σ).f 0 =
    r.hom ≫ constantCoefficient T σ ≫ G.map s.inv at hC
  change (godementConstantAugmentation R T).f 0 ≫ (coefficient T σ).f 0 =
    (constantCoefficientComplex T σ).f 0 ≫ G.map ((godementConstantAugmentation S T).f 0)
  calc
    _ = (r.hom ≫ (NativeGodement.augmentation R T).app (constantSheaf R T) ≫ eK.inv) ≫
        (coefficient T σ).f 0 := congrArg (fun m => m ≫ (coefficient T σ).f 0) hR
    _ = (r.hom ≫ constantCoefficient T σ ≫ G.map s.inv) ≫
        G.map (s.hom ≫ (NativeGodement.augmentation S T).app (constantSheaf S T) ≫ eL.inv) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [reassoc_of% hS, hm, reassoc_of% (nat_augmentation T σ)]
    _ = _ := (congrArg₂ (fun a b => a ≫ b) hC (congrArg (fun m => G.map m) hL)).symm

/-- The selected global coefficient map is the actual direct image of the
local coefficient map, followed by the original restriction/direct-image iso. -/
theorem direct_image {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    godementCoefficient D σ =
      directImageComplexMap R D.inclusion (coefficient (TopCat.of D.openComplement) σ) ≫
        (ScalarDirectImageComplex.iso σ D.inclusion
          (extendNat (godementConstantNat S (TopCat.of D.openComplement)))).hom := by
  let O := TopCat.of D.openComplement
  let G := restrict O σ
  let K := godementConstantNat R O
  let L := godementConstantNat S O
  let w := coefficient O σ
  let e := ScalarDirectImageComplex.iso σ D.inclusion (extendNat L)
  let u := directImageComplexMap R D.inclusion w ≫ e.hom
  symm
  apply (Classical.choose_spec (exists_godementCoefficient D σ)).2
  intro q V
  let H : ModuleSheaf R O ⥤ ModuleSheaf R X.space :=
    TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion
  have hn := normalized O σ q
  have hm := congrArg (fun z => H.map z) hn
  simp only [Functor.map_comp] at hm
  have hv := NatTrans.congr_app (congrArg (fun z => z.hom) hm) (op V)
  simp only [HomologicalComplex.comp_f, ScalarDirectImageComplex.iso_hom_f]
  change ((H.map (K.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).inv ≫
    H.map (w.f q) ≫ H.map (G.map (L.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).hom)).hom.app (op V)) = _
  exact hv

end CodexAIGC.GodementCoefficientNormalization

#print axioms CodexAIGC.GodementCoefficientNormalization.normalized
#print axioms CodexAIGC.GodementCoefficientNormalization.nat_augmentation
#print axioms CodexAIGC.GodementCoefficientNormalization.augmentation_square
#print axioms CodexAIGC.GodementCoefficientNormalization.direct_image
