import CodexAIGCSmoothPullbackSheaf
import CodexAIGCSmoothSectionsModel
import CodexAIGCSmoothDeRhamPullback
import CodexAIGCDirectImageComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.SmoothPullbackSections
open MixedHodge MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
local instance (Z : AnalyticManifold) : (nativeGlobalSections ℂ Z.space).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem global_naturality {A B : ModuleSheaf ℂ X.space} (u : A ⟶ B) :
    (nativeGlobalSections ℂ Y.space).map ((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map u) ≫
      (globalPushforwardIso ℂ f B).hom =
    (globalPushforwardIso ℂ f A).hom ≫ (nativeGlobalSections ℂ X.space).map u := by
  have hY := (globalSectionsWholeIso Y.space ℂ).hom.naturality
    ((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map u)
  have hX := (globalSectionsWholeIso X.space ℂ).inv.naturality u
  change (nativeGlobalSections ℂ Y.space).map ((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map u) ≫
      ((globalSectionsWholeIso Y.space ℂ).hom.app _ ≫ (globalSectionsWholeIso X.space ℂ).inv.app _) =
    ((globalSectionsWholeIso Y.space ℂ).hom.app _ ≫ (globalSectionsWholeIso X.space ℂ).inv.app _) ≫
      (nativeGlobalSections ℂ X.space).map u
  rw [← Category.assoc,hY,Category.assoc]
  have hX' : (wholeSections Y.space ℂ).map ((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map u) ≫
      (globalSectionsWholeIso X.space ℂ).inv.app B =
    (globalSectionsWholeIso X.space ℂ).inv.app A ≫ (nativeGlobalSections ℂ X.space).map u := hX
  simpa only [Category.assoc] using congrArg
    (fun t => (globalSectionsWholeIso Y.space ℂ).hom.app
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj A) ≫ t) hX'

theorem nat_square (p : ℕ) :
    (SmoothSectionsModel.natUnit Y).f p ≫
      (nativeGlobalSections ℂ Y.space).map (SmoothPullbackSheaf.sheafMap f hf p) ≫
      (globalPushforwardIso ℂ f (smoothFormSheaf X p)).hom =
    (SmoothDeRhamPullback.natMap X Y f hf).f p ≫ (SmoothSectionsModel.natUnit X).f p := by
  let a := SmoothPullbackSheaf.sheafMap f hf p
  let EX := globalSectionsWholeIso X.space ℂ
  let EY := globalSectionsWholeIso Y.space ℂ
  let sX := ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app
    (smoothFormPresheaf X p)).app (op ⊤)
  let sY := ((sheafificationAdjunction (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).unit.app
    (smoothFormPresheaf Y p)).app (op ⊤)
  have hn := EY.inv.naturality a
  change (wholeSections Y.space ℂ).map a ≫ EY.inv.app ((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj
      (smoothFormSheaf X p)) = EY.inv.app (smoothFormSheaf Y p) ≫ (nativeGlobalSections ℂ Y.space).map a at hn
  have hu := NatTrans.congr_app (SmoothPullbackSheaf.unit_formula f hf p) (op (⊤ : Opens Y.space))
  change sY ≫ (wholeSections Y.space ℂ).map a =
    ModuleCat.ofHom (smoothPullback X Y f hf p) ≫ sX at hu
  change (sY ≫ EY.inv.app (smoothFormSheaf Y p)) ≫ (nativeGlobalSections ℂ Y.space).map a ≫
      (EY.hom.app ((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj (smoothFormSheaf X p)) ≫
        EX.inv.app (smoothFormSheaf X p)) =
    ModuleCat.ofHom (smoothPullback X Y f hf p) ≫ (sX ≫ EX.inv.app (smoothFormSheaf X p))
  rw [Category.assoc,← reassoc_of% hn]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc,hu,Category.assoc]

theorem square :
    SmoothSectionsModel.unit Y ≫
      ((nativeGlobalSections ℂ Y.space).mapHomologicalComplex (.up ℤ)).map (SmoothPullbackSheaf.map f hf) ≫
      (globalPushforwardComplexIso ℂ f (smoothSheafDR X)).hom =
    SmoothDeRhamPullback.map X Y f hf ≫ SmoothSectionsModel.unit X := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    let GY := nativeGlobalSections ℂ Y.space
    let GX := nativeGlobalSections ℂ X.space
    let P := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
    let eGY := (smoothGlobalNat Y).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)
    let eGX := (smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)
    let eSY := (smoothSheafDRNat Y).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)
    let eSX := (smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)
    have huY : (SmoothSectionsModel.unit Y).f (n : ℤ) =
        eGY.hom ≫ (SmoothSectionsModel.natUnit Y).f n ≫ GY.map eSY.inv :=
      ExtendToFunctorMap.map_f GY (smoothSheafDRNat Y) ComplexShape.embeddingUpNat
        (SmoothSectionsModel.natUnit Y) n
    have huX : (SmoothSectionsModel.unit X).f (n : ℤ) =
        eGX.hom ≫ (SmoothSectionsModel.natUnit X).f n ≫ GX.map eSX.inv :=
      ExtendToFunctorMap.map_f GX (smoothSheafDRNat X) ComplexShape.embeddingUpNat
        (SmoothSectionsModel.natUnit X) n
    have hmS : (SmoothPullbackSheaf.map f hf).f (n : ℤ) =
        eSY.hom ≫ SmoothPullbackSheaf.sheafMap f hf n ≫ P.map eSX.inv :=
      SmoothPullbackSheaf.map_f f hf n
    have hmG : (SmoothDeRhamPullback.map X Y f hf).f (n : ℤ) =
        eGY.hom ≫ (SmoothDeRhamPullback.natMap X Y f hf).f n ≫ eGX.inv :=
      SmoothDeRhamPullback.map_f X Y f hf n
    have hp := global_naturality f eSX.inv
    change GY.map (P.map eSX.inv) ≫ (globalPushforwardIso ℂ f ((smoothSheafDR X).X (n : ℤ))).hom =
      (globalPushforwardIso ℂ f (smoothFormSheaf X n)).hom ≫ GX.map eSX.inv at hp
    have hc : GY.map eSY.inv ≫ GY.map eSY.hom = 𝟙 _ := by
      rw [← GY.map_comp,eSY.inv_hom_id,CategoryTheory.Functor.map_id]
    have hnat := nat_square f hf n
    change (SmoothSectionsModel.natUnit Y).f n ≫ GY.map (SmoothPullbackSheaf.sheafMap f hf n) ≫
        (globalPushforwardIso ℂ f (smoothFormSheaf X n)).hom =
      (SmoothDeRhamPullback.natMap X Y f hf).f n ≫ (SmoothSectionsModel.natUnit X).f n at hnat
    change (SmoothSectionsModel.unit Y).f (n : ℤ) ≫ GY.map ((SmoothPullbackSheaf.map f hf).f (n : ℤ)) ≫
        (globalPushforwardIso ℂ f ((smoothSheafDR X).X (n : ℤ))).hom =
      (SmoothDeRhamPullback.map X Y f hf).f (n : ℤ) ≫ (SmoothSectionsModel.unit X).f (n : ℤ)
    rw [huY,huX,hmS,hmG]
    simp only [CategoryTheory.Functor.map_comp,Category.assoc]
    rw [reassoc_of% hc,eGX.inv_hom_id_assoc,hp,reassoc_of% hnat]
  · exact ((smoothGlobalNat Y).isZero_extend_X ComplexShape.embeddingUpNat n (by
      intro p hp
      change (p : ℤ) = n at hp
      omega)).eq_of_src _ _

end CodexAIGC.SmoothPullbackSections
