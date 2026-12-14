import CodexAIGCPetersSteenbrinkCh05Sec03RationalGeometricFaces
import CodexAIGCNormalizedConstantComposition
import CodexAIGCNativeGodementResolutionRestrictionCompatibility20261130

/-!
# Coefficients and the actual constant Godement pullback

Compilation candidate. The first square is proved on the actual constant
presheaf generators, before any spatial Godement resolution or augmentation
pushforward. The natural-degree square then uses the specified resolution
comparison and the existing coefficient-restriction isomorphism.

No geometric coface naturality field is assumed. The old coface identity,
composition, and change-of-coefficients declarations are not used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

/-- Change of constants commutes with the specified continuous-map unit.
Both routes are fixed on every genuine constant presheaf generator. -/
theorem constantDirectImageUnit_changeCoefficients
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantDirectImageUnit R f ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map (constantCoefficient X φ) =
      constantCoefficient Y φ ≫
        (restrict Y φ).map (constantDirectImageUnit S f) := by
  apply CodexAIGC.NormalizedConstantComposition.map_ext R Y
  intro V a
  have hR :
      ((constantDirectImageUnit R f).hom.app (op V)).hom
          (((constantSectionUnit R Y).app (op V)).hom a) =
        ((constantSectionUnit R X).app (op (Opens.comap f.hom V))).hom a :=
    (Classical.choose_spec (exists_constantDirectImageUnit R f)).1 V a
  have hX :
      ((constantCoefficient X φ).hom.app (op (Opens.comap f.hom V))).hom
          (((constantSectionUnit R X).app (op (Opens.comap f.hom V))).hom a) =
        ((constantSectionUnit S X).app (op (Opens.comap f.hom V))).hom (φ a) :=
    (Classical.choose_spec (exists_constantCoefficient X φ)).1 (Opens.comap f.hom V) a
  have hY :
      ((constantCoefficient Y φ).hom.app (op V)).hom
          (((constantSectionUnit R Y).app (op V)).hom a) =
        ((constantSectionUnit S Y).app (op V)).hom (φ a) :=
    (Classical.choose_spec (exists_constantCoefficient Y φ)).1 V a
  have hS :
      ((constantDirectImageUnit S f).hom.app (op V)).hom
          (((constantSectionUnit S Y).app (op V)).hom (φ a)) =
        ((constantSectionUnit S X).app (op (Opens.comap f.hom V))).hom (φ a) :=
    (Classical.choose_spec (exists_constantDirectImageUnit S f)).1 V (φ a)
  change ((constantCoefficient X φ).hom.app (op (Opens.comap f.hom V))).hom
      (((constantDirectImageUnit R f).hom.app (op V)).hom
        (((constantSectionUnit R Y).app (op V)).hom a)) =
    ((constantDirectImageUnit S f).hom.app (op V)).hom
      (((constantCoefficient Y φ).hom.app (op V)).hom
        (((constantSectionUnit R Y).app (op V)).hom a))
  calc
    _ = ((constantCoefficient X φ).hom.app (op (Opens.comap f.hom V))).hom
        (((constantSectionUnit R X).app (op (Opens.comap f.hom V))).hom a) :=
      congrArg ((constantCoefficient X φ).hom.app (op (Opens.comap f.hom V))).hom hR
    _ = ((constantSectionUnit S X).app (op (Opens.comap f.hom V))).hom (φ a) := hX
    _ = ((constantDirectImageUnit S f).hom.app (op V)).hom
        (((constantSectionUnit S Y).app (op V)).hom (φ a)) := hS.symm
    _ = _ := congrArg ((constantDirectImageUnit S f).hom.app (op V)).hom hY.symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open NativeModuleSheaves NativeSheafCoefficients NativeGodement
open PetersSteenbrink.Ch04
open NativeGodement.DirectImageComparison

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Inverting the two vertical isomorphisms of a commutative square is
pure category theory; this lemma does not unfold a Godement object. -/
private theorem inverse_square {C : Type*} [Category C]
    {A B D E : C} (a : A ≅ B) (b : D ≅ E)
    (u : D ⟶ A) (v : E ⟶ B) (h : u ≫ a.hom = b.hom ≫ v) :
    v ≫ a.inv = b.inv ≫ u := by
  apply (cancel_epi b.hom).1
  calc
    b.hom ≫ (v ≫ a.inv) = (b.hom ≫ v) ≫ a.inv := (Category.assoc _ _ _).symm
    _ = (u ≫ a.hom) ≫ a.inv := congrArg (fun z => z ≫ a.inv) h.symm
    _ = u := by simp only [Category.assoc, a.hom_inv_id, Category.comp_id]
    _ = b.hom ≫ (b.inv ≫ u) := by
      simp only [b.hom_inv_id_assoc]

/-- The proved scalar-resolution square in the inverse comparison
direction needed by the actual coefficient morphism. -/
theorem resolutionMap_changeCoefficients_inv {X Y : TopCat.{0}}
    (f : X ⟶ Y) (A : ModuleSheaf S X) :
    resolutionMap R f ((restrict X φ).obj A) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).map
          (restrictGodementResolutionIso X φ A).inv =
      (restrictGodementResolutionIso Y φ
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)).inv ≫
        ((restrict Y φ).mapHomologicalComplex (.up ℕ)).map (resolutionMap S f A) := by
  exact inverse_square
    (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).mapIso
      (restrictGodementResolutionIso X φ A))
    (restrictGodementResolutionIso Y φ
      ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A))
    (((restrict Y φ).mapHomologicalComplex (.up ℕ)).map (resolutionMap S f A))
    (resolutionMap R f ((restrict X φ).obj A))
    (resolutionMap_restrictScalars φ f A)

/-- Paste four supplied squares without inspecting the objects carried
by their morphisms. The application below supplies the actual four squares. -/
private theorem pasting_square {V : Type*} [Category V]
    {A B C D E F G H I : V}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    (e : A ⟶ F) (f : F ⟶ H) (g : H ⟶ I) (h : I ⟶ E)
    (k : B ⟶ G) (l : G ⟶ D) (m : F ⟶ G) (n : G ⟶ I)
    (h₁ : b ≫ c = k ≫ l) (h₂ : a ≫ k = e ≫ m)
    (h₃ : l ≫ d = n ≫ h) (h₄ : m ≫ n = f ≫ g) :
    (a ≫ b) ≫ (c ≫ d) = (e ≫ f) ≫ (g ≫ h) := by
  calc
    _ = a ≫ (b ≫ c) ≫ d := by simp only [Category.assoc]
    _ = a ≫ (k ≫ l) ≫ d := congrArg (fun z => a ≫ z ≫ d) h₁
    _ = (a ≫ k) ≫ (l ≫ d) := by simp only [Category.assoc]
    _ = (e ≫ m) ≫ (n ≫ h) := congrArg₂ (fun x y => x ≫ y) h₂ h₃
    _ = e ≫ (m ≫ n) ≫ h := by simp only [Category.assoc]
    _ = e ≫ (f ≫ g) ≫ h := congrArg (fun z => e ≫ z ≫ h) h₄
    _ = _ := by simp only [Category.assoc]

/-- The actual coefficient map on Godement resolutions commutes with
the actual constant pullback, before zero extension or ambient pushforward. -/
theorem constantGodementPullbackNat_changeCoefficients {X Y : TopCat.{0}}
    (f : X ⟶ Y) :
    constantGodementPullbackNat R f ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).map
          (godementCoefficientNat X φ) =
      godementCoefficientNat Y φ ≫
        ((restrict Y φ).mapHomologicalComplex (.up ℕ)).map
          (constantGodementPullbackNat S f) := by
  let PR : ModuleSheaf R X ⥤ ModuleSheaf R Y := TopCat.Sheaf.pushforward (ModuleCat R) f
  let PS : ModuleSheaf S X ⥤ ModuleSheaf S Y := TopCat.Sheaf.pushforward (ModuleCat S) f
  letI : PR.Additive := NativeGodement.DirectImageComparison.directImageAdditive R f
  letI : PS.Additive := NativeGodement.DirectImageComparison.directImageAdditive S f
  let HX : ModuleSheaf S X ⥤ ModuleSheaf R X := restrict X φ
  let HY : ModuleSheaf S Y ⥤ ModuleSheaf R Y := restrict Y φ
  let GX : ModuleSheaf R X ⥤ CochainComplex (ModuleSheaf R X) ℕ := resolutionFunctor R X
  let GY : ModuleSheaf R Y ⥤ CochainComplex (ModuleSheaf R Y) ℕ := resolutionFunctor R Y
  let GS : ModuleSheaf S Y ⥤ CochainComplex (ModuleSheaf S Y) ℕ := resolutionFunctor S Y
  let P : CochainComplex (ModuleSheaf R X) ℕ ⥤ CochainComplex (ModuleSheaf R Y) ℕ :=
    PR.mapHomologicalComplex (.up ℕ)
  let H : CochainComplex (ModuleSheaf S Y) ℕ ⥤ CochainComplex (ModuleSheaf R Y) ℕ :=
    HY.mapHomologicalComplex (.up ℕ)
  let cX : constantSheaf R X ⟶ HX.obj (constantSheaf S X) := constantCoefficient X φ
  let cY : constantSheaf R Y ⟶ HY.obj (constantSheaf S Y) := constantCoefficient Y φ
  let uR : constantSheaf R Y ⟶ PR.obj (constantSheaf R X) := constantDirectImageUnit R f
  let uS : constantSheaf S Y ⟶ PS.obj (constantSheaf S X) := constantDirectImageUnit S f
  let eX : (HX.mapHomologicalComplex (.up ℕ)).obj (godementConstantNat S X) ≅
      GX.obj (HX.obj (constantSheaf S X)) :=
    restrictGodementResolutionIso X φ (constantSheaf S X)
  let eY : H.obj (godementConstantNat S Y) ≅ GY.obj (HY.obj (constantSheaf S Y)) :=
    restrictGodementResolutionIso Y φ (constantSheaf S Y)
  let eP : H.obj (GS.obj (PS.obj (constantSheaf S X))) ≅
      GY.obj (HY.obj (PS.obj (constantSheaf S X))) :=
    restrictGodementResolutionIso Y φ (PS.obj (constantSheaf S X))
  let dR : GY.obj (PR.obj (constantSheaf R X)) ⟶ P.obj (GX.obj (constantSheaf R X)) :=
    resolutionMap R f (constantSheaf R X)
  let dH : GY.obj (PR.obj (HX.obj (constantSheaf S X))) ⟶
      P.obj (GX.obj (HX.obj (constantSheaf S X))) :=
    resolutionMap R f (HX.obj (constantSheaf S X))
  let dS : GS.obj (PS.obj (constantSheaf S X)) ⟶
      (PS.mapHomologicalComplex (.up ℕ)).obj (godementConstantNat S X) :=
    resolutionMap S f (constantSheaf S X)
  have hunit : uR ≫ PR.map cX = cY ≫ HY.map uS :=
    constantDirectImageUnit_changeCoefficients φ f
  have hres : GY.map (PR.map cX) ≫ dH = dR ≫ P.map (GX.map cX) :=
    resolutionMap_naturality R f cX
  have hinv : dH ≫ P.map eX.inv = eP.inv ≫ H.map dS :=
    resolutionMap_changeCoefficients_inv φ f (constantSheaf S X)
  have hnat : GY.map (HY.map uS) ≫ eP.inv = eY.inv ≫ H.map (GS.map uS) :=
    (restrictGodementResolutionNatIso Y φ).inv.naturality uS
  have hunit' : GY.map uR ≫ GY.map (PR.map cX) = GY.map cY ≫ GY.map (HY.map uS) :=
    (GY.map_comp uR (PR.map cX)).symm.trans
      ((congrArg GY.map hunit).trans (GY.map_comp cY (HY.map uS)))
  change (GY.map uR ≫ dR) ≫ P.map (GX.map cX ≫ eX.inv) =
    (GY.map cY ≫ eY.inv) ≫ H.map (GS.map uS ≫ dS)
  calc
    (GY.map uR ≫ dR) ≫ P.map (GX.map cX ≫ eX.inv) =
        (GY.map uR ≫ dR) ≫ (P.map (GX.map cX) ≫ P.map eX.inv) :=
      congrArg (fun z => (GY.map uR ≫ dR) ≫ z) (P.map_comp (GX.map cX) eX.inv)
    _ = (GY.map cY ≫ eY.inv) ≫ (H.map (GS.map uS) ≫ H.map dS) :=
      pasting_square (GY.map uR) dR (P.map (GX.map cX)) (P.map eX.inv)
        (GY.map cY) eY.inv (H.map (GS.map uS)) (H.map dS)
        (GY.map (PR.map cX)) dH (GY.map (HY.map uS)) eP.inv
        hres.symm hunit' hinv hnat
    _ = (GY.map cY ≫ eY.inv) ≫ H.map (GS.map uS ≫ dS) := by
      exact congrArg (fun z => (GY.map cY ≫ eY.inv) ≫ z) (H.map_comp (GS.map uS) dS).symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
