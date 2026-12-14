import CodexAIGCScalarDirectImageComplex
import CodexAIGCDirectImageComposition

/-!
# Scalar change through actual direct images and a spatial square

Candidate. Every map below is an existing direct-image map followed by the
existing componentwise identity comparison. Naturality is proved before any
augmentation pushforward; no faithfulness or exactness assertion is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.CoefficientDirectImage
open NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData
open PetersSteenbrink.Ch04

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Push an actual coefficient morphism, using the specified scalar
direct-image comparison. -/
def push {X Y : TopCat.{0}} (f : X ⟶ Y)
    {K : Complex R X} {L : Complex S X}
    (u : K ⟶ (restrictComplex X φ).obj L) :
    directImageComplex R f K ⟶ (restrictComplex Y φ).obj (directImageComplex S f L) :=
  directImageComplexMap R f u ≫ (CodexAIGC.ScalarDirectImageComplex.iso φ f L).hom

theorem push_f {X Y : TopCat.{0}} (f : X ⟶ Y)
    {K : Complex R X} {L : Complex S X}
    (u : K ⟶ (restrictComplex X φ).obj L) (n : ℤ) :
    (push φ f u).f n = (TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n) := by
  simp only [push, HomologicalComplex.comp_f,
    CodexAIGC.ScalarDirectImageComplex.iso_hom_f, Category.comp_id] <;> rfl

/-- A given square of ordinary coefficient morphisms remains a square
after applying the actual direct image. -/
theorem map_square {X Y : TopCat.{0}} (f : X ⟶ Y)
    {K K' : Complex R X} {L L' : Complex S X}
    (u : K ⟶ K') (v : L ⟶ L')
    (c : K ⟶ (restrictComplex X φ).obj L)
    (c' : K' ⟶ (restrictComplex X φ).obj L')
    (h : u ≫ c' = c ≫ (restrictComplex X φ).map v) :
    directImageComplexMap R f u ≫ push φ f c' =
      push φ f c ≫ (restrictComplex Y φ).map (directImageComplexMap S f v) := by
  apply HomologicalComplex.hom_ext
  intro n
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  have hn : u.f n ≫ c'.f n = c.f n ≫ (restrict X φ).map (v.f n) := by
    simpa only [HomologicalComplex.comp_f, restrictComplex,
      Functor.mapHomologicalComplex_map_f] using congrArg (fun a => a.f n) h
  simp only [HomologicalComplex.comp_f, push_f, restrictComplex,
    Functor.mapHomologicalComplex_map_f]
  change P.map (u.f n) ≫ P.map (c'.f n) =
    P.map (c.f n) ≫ P.map ((restrict X φ).map (v.f n))
  calc
    _ = P.map (u.f n ≫ c'.f n) := (P.map_comp _ _).symm
    _ = P.map (c.f n ≫ (restrict X φ).map (v.f n)) := congrArg P.map hn
    _ = _ := P.map_comp _ _

/-- Compatibility with the specified direct-image composition hom. -/
theorem composition_hom {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {K : Complex R X} {L : Complex S X}
    (u : K ⟶ (restrictComplex X φ).obj L) :
    push φ g (push φ f u) ≫
        (restrictComplex Z φ).map (CodexAIGC.DirectImageComposition.complexIso S f g L).hom =
      (CodexAIGC.DirectImageComposition.complexIso R f g K).hom ≫ push φ (f ≫ g) u := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, push_f, restrictComplex,
    Functor.mapHomologicalComplex_map_f, CodexAIGC.DirectImageComposition.complexIso_hom_f,
    Functor.map_id, Category.comp_id, Category.id_comp] <;> rfl

/-- The corresponding compatibility in the inverse comparison direction. -/
theorem composition_inv {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {K : Complex R X} {L : Complex S X}
    (u : K ⟶ (restrictComplex X φ).obj L) :
    (CodexAIGC.DirectImageComposition.complexIso R f g K).inv ≫ push φ g (push φ f u) =
      push φ (f ≫ g) u ≫
        (restrictComplex Z φ).map (CodexAIGC.DirectImageComposition.complexIso S f g L).inv := by
  apply HomologicalComplex.hom_ext
  intro n
  change (𝟙 _) ≫ (push φ g (push φ f u)).f n =
    (push φ (f ≫ g) u).f n ≫ (restrict Z φ).map (𝟙 _)
  simp only [push_f, Functor.map_id, Category.comp_id, Category.id_comp] <;> rfl

/-- Equality transport of spatial maps commutes with the actual scalar
comparison by equality elimination. -/
theorem transport {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : f = g)
    {K : Complex R X} {L : Complex S X}
    (u : K ⟶ (restrictComplex X φ).obj L) :
    eqToHom (congrArg (fun a => directImageComplex R a K) h) ≫ push φ g u =
      push φ f u ≫
        (restrictComplex Y φ).map
          (eqToHom (congrArg (fun a => directImageComplex S a L) h)) := by
  subst g
  simp only [eqToHom_refl, Category.id_comp]
  exact (Category.comp_id (push φ f u)).symm.trans
    (congrArg (fun v => push φ f u ≫ v)
      ((restrictComplex Y φ).map_id (directImageComplex S f L)).symm)

/-- The existing direct-image expression associated with a spatial square. -/
def transportPullback (A : Type) [CommRing A]
    {X₀ Y₀ X Y : TopCat.{0}} (f : X₀ ⟶ Y₀)
    (a : Y₀ ⟶ Y) (b : X₀ ⟶ X) (g : X ⟶ Y) (h : f ≫ a = b ≫ g)
    {K : Complex A Y₀} {L : Complex A X₀}
    (u : K ⟶ directImageComplex A f L) :
    directImageComplex A a K ⟶ directImageComplex A g (directImageComplex A b L) :=
  directImageComplexMap A a u ≫
    (CodexAIGC.DirectImageComposition.complexIso A f a L).hom ≫
    eqToHom (congrArg (fun t => directImageComplex A t L) h) ≫
    (CodexAIGC.DirectImageComposition.complexIso A b g L).inv

/-- An actual coefficient square on the smaller spaces transports through
the given commutative spatial square. All endpoint identifications are the
existing direct-image composition and equality-transport maps. -/
theorem transportPullback_square
    {X₀ Y₀ X Y : TopCat.{0}} (f : X₀ ⟶ Y₀)
    (a : Y₀ ⟶ Y) (b : X₀ ⟶ X) (g : X ⟶ Y) (h : f ≫ a = b ≫ g)
    {KR : Complex R Y₀} {KS : Complex S Y₀}
    {LR : Complex R X₀} {LS : Complex S X₀}
    (uR : KR ⟶ directImageComplex R f LR)
    (uS : KS ⟶ directImageComplex S f LS)
    (cK : KR ⟶ (restrictComplex Y₀ φ).obj KS)
    (cL : LR ⟶ (restrictComplex X₀ φ).obj LS)
    (hs : uR ≫ push φ f cL = cK ≫ (restrictComplex Y₀ φ).map uS) :
    transportPullback R f a b g h uR ≫ push φ g (push φ b cL) =
      push φ a cK ≫ (restrictComplex Y φ).map (transportPullback S f a b g h uS) := by
  let H := restrictComplex Y φ
  let AR := directImageComplexMap R a uR
  let AS := directImageComplexMap S a uS
  let iR := CodexAIGC.DirectImageComposition.complexIso R f a LR
  let iS := CodexAIGC.DirectImageComposition.complexIso S f a LS
  let jR := CodexAIGC.DirectImageComposition.complexIso R b g LR
  let jS := CodexAIGC.DirectImageComposition.complexIso S b g LS
  let tR := eqToHom (congrArg (fun t => directImageComplex R t LR) h)
  let tS := eqToHom (congrArg (fun t => directImageComplex S t LS) h)
  have hj : jR.inv ≫ push φ g (push φ b cL) = push φ (b ≫ g) cL ≫ H.map jS.inv :=
    composition_inv φ b g cL
  have ht : tR ≫ push φ (b ≫ g) cL = push φ (f ≫ a) cL ≫ H.map tS :=
    transport φ h cL
  have hi : iR.hom ≫ push φ (f ≫ a) cL = push φ a (push φ f cL) ≫ H.map iS.hom :=
    (composition_hom φ f a cL).symm
  have hm : AR ≫ push φ a (push φ f cL) = push φ a cK ≫ H.map AS :=
    map_square φ a uR uS cK (push φ f cL) hs
  change (AR ≫ iR.hom ≫ tR ≫ jR.inv) ≫ push φ g (push φ b cL) =
    push φ a cK ≫ H.map (AS ≫ iS.hom ≫ tS ≫ jS.inv)
  calc
    _ = AR ≫ iR.hom ≫ tR ≫ (jR.inv ≫ push φ g (push φ b cL)) := by
      simp only [Category.assoc]
    _ = AR ≫ iR.hom ≫ tR ≫ (push φ (b ≫ g) cL ≫ H.map jS.inv) :=
      congrArg (fun z => AR ≫ iR.hom ≫ tR ≫ z) hj
    _ = AR ≫ iR.hom ≫ (tR ≫ push φ (b ≫ g) cL) ≫ H.map jS.inv := by
      simp only [Category.assoc]
    _ = AR ≫ iR.hom ≫ (push φ (f ≫ a) cL ≫ H.map tS) ≫ H.map jS.inv :=
      congrArg (fun z => AR ≫ iR.hom ≫ z ≫ H.map jS.inv) ht
    _ = AR ≫ (iR.hom ≫ push φ (f ≫ a) cL) ≫ H.map tS ≫ H.map jS.inv := by
      simp only [Category.assoc]
    _ = AR ≫ (push φ a (push φ f cL) ≫ H.map iS.hom) ≫ H.map tS ≫ H.map jS.inv :=
      congrArg (fun z => AR ≫ z ≫ H.map tS ≫ H.map jS.inv) hi
    _ = (AR ≫ push φ a (push φ f cL)) ≫ H.map iS.hom ≫ H.map tS ≫ H.map jS.inv := by
      simp only [Category.assoc]
    _ = (push φ a cK ≫ H.map AS) ≫ H.map iS.hom ≫ H.map tS ≫ H.map jS.inv :=
      congrArg (fun z => z ≫ H.map iS.hom ≫ H.map tS ≫ H.map jS.inv) hm
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.CoefficientDirectImage
