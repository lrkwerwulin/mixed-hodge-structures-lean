import CodexAIGCConstantCoefficientGodementNaturality20261130
import CodexAIGCExtendToFunctorMapCoherence20261130

/-!
# Coefficients on the actual integer-extended constant resolution

Candidate. The coefficient morphism used here is the existing natural-degree
morphism extended by the existing extension/functor comparison. Its ambient
pushforward is identified with the original chosen `godementCoefficient` by
that declaration's proved uniqueness, not by choosing a new normalization.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData
open PetersSteenbrink.Ch04

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The precise integer-extended morphism already used in the construction
of the original ambient coefficient morphism. -/
def constantGodementCoefficientExtended (X : TopCat.{0}) :
    extendNat (godementConstantNat R X) ⟶
      (restrictComplex X φ).obj (extendNat (godementConstantNat S X)) :=
  CodexAIGC.ExtendToFunctorMap.map (restrict X φ) (godementConstantNat S X)
    ComplexShape.embeddingUpNat (godementCoefficientNat X φ)

/-- Before the presentation change to `directImageComplex`, the integer
square follows from composition of the actual extension comparisons. -/
theorem constantGodementPullback_extended_square {X Y : TopCat.{0}} (f : X ⟶ Y) :
    CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) f)
        (godementConstantNat R X) ComplexShape.embeddingUpNat
          (constantGodementPullbackNat R f) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
          (constantGodementCoefficientExtended φ X) =
      constantGodementCoefficientExtended φ Y ≫
        ((restrict Y φ).mapHomologicalComplex (.up ℤ)).map
          (CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat S) f)
            (godementConstantNat S X) ComplexShape.embeddingUpNat
              (constantGodementPullbackNat S f)) := by
  let PR : ModuleSheaf R X ⥤ ModuleSheaf R Y := TopCat.Sheaf.pushforward (ModuleCat R) f
  let PS : ModuleSheaf S X ⥤ ModuleSheaf S Y := TopCat.Sheaf.pushforward (ModuleCat S) f
  letI : PR.Additive := NativeGodement.DirectImageComparison.directImageAdditive R f
  letI : PS.Additive := NativeGodement.DirectImageComparison.directImageAdditive S f
  let HX : ModuleSheaf S X ⥤ ModuleSheaf R X := restrict X φ
  let HY : ModuleSheaf S Y ⥤ ModuleSheaf R Y := restrict Y φ
  let e := ComplexShape.embeddingUpNat
  let L := godementConstantNat S X
  let KR := godementConstantNat R X
  let KY := godementConstantNat R Y
  let KS := godementConstantNat S Y
  let uR := constantGodementPullbackNat R f
  let uS := constantGodementPullbackNat S f
  let cX := godementCoefficientNat X φ
  let cY := godementCoefficientNat Y φ
  have h : uR ≫ (PR.mapHomologicalComplex (.up ℕ)).map cX =
      cY ≫ (HY.mapHomologicalComplex (.up ℕ)).map uS :=
    constantGodementPullbackNat_changeCoefficients φ f
  calc
    _ = CodexAIGC.ExtendToFunctorMap.map (HX ⋙ PR) L e
        (uR ≫ (PR.mapHomologicalComplex (.up ℕ)).map cX) :=
      (CodexAIGC.ExtendToFunctorMap.map_cross_comp e HX PR L KR KY uR cX).symm
    _ = CodexAIGC.ExtendToFunctorMap.map (HX ⋙ PR) L e
        (cY ≫ (HY.mapHomologicalComplex (.up ℕ)).map uS) :=
      congrArg (fun a => CodexAIGC.ExtendToFunctorMap.map (HX ⋙ PR) L e a) h
    _ = _ := CodexAIGC.ExtendToFunctorMap.map_cross_comp e PS HY L KS KY cY uS

/-- Coefficient naturality for the original integer constant pullback,
including the original direct-image presentation isomorphism. -/
theorem constantGodementPullback_changeCoefficients {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantGodementPullback R f ≫
        directImageComplexMap R f (constantGodementCoefficientExtended φ X) ≫
          (CodexAIGC.ScalarDirectImageComplex.iso φ f
            (extendNat (godementConstantNat S X))).hom =
      constantGodementCoefficientExtended φ Y ≫
        (restrictComplex Y φ).map (constantGodementPullback S f) := by
  have h := constantGodementPullback_extended_square φ f
  apply HomologicalComplex.hom_ext
  intro n
  have hn := congrArg (fun a => a.f n) h
  simp only [HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f] at hn
  simp only [constantGodementPullback, HomologicalComplex.comp_f,
    mappedDirectImageIso_hom_f, CodexAIGC.ScalarDirectImageComplex.iso_hom_f,
    restrictComplex, Functor.mapHomologicalComplex_map_f,
    Functor.map_comp, Functor.map_id, Category.comp_id, Category.id_comp]
  exact hn

/-- The existing choice is the actual extension-and-direct-image formula
used in its original existence proof. No property is imposed on the caller. -/
theorem godementCoefficient_eq_constructed {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    godementCoefficient D φ =
      directImageComplexMap R D.inclusion
        (constantGodementCoefficientExtended φ (TopCat.of D.openComplement)) ≫
          (CodexAIGC.ScalarDirectImageComplex.iso φ D.inclusion
            (extendNat (godementConstantNat S (TopCat.of D.openComplement)))).hom := by
  symm
  apply (Classical.choose_spec (exists_godementCoefficient D φ)).2
  intro q V
  let O := TopCat.of D.openComplement
  let G : ModuleSheaf S O ⥤ ModuleSheaf R O := restrict O φ
  letI : G.Additive :=
    NativeSheafCoefficients.restrict_additive (R := R) (S := S) O φ
  letI : G.PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_additive G
  let K := godementConstantNat R O
  let L := godementConstantNat S O
  let a := godementCoefficientNat O φ
  let w := constantGodementCoefficientExtended φ O
  let H : ModuleSheaf R O ⥤ ModuleSheaf R X.space :=
    TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion
  have hn := CodexAIGC.ScalarDirectImageComplex.extension_normalized G K L
    ComplexShape.embeddingUpNat a q
  change (K.extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).inv ≫ w.f q ≫
      G.map (L.extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).hom = a.f q at hn
  have hm := congrArg (fun z => H.map z) hn
  simp only [Functor.map_comp] at hm
  have hv := NatTrans.congr_app (congrArg (fun z => z.hom) hm) (op V)
  simp only [HomologicalComplex.comp_f,
    CodexAIGC.ScalarDirectImageComplex.iso_hom_f, Category.comp_id]
  change ((H.map (K.extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).inv ≫
      H.map (w.f q) ≫ H.map (G.map (L.extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)).hom)).hom.app (op V)) = _
  exact hv

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
