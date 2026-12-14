import CodexAIGCNativeGodementDirectImageRestrictionCompatibility20261130
import CodexAIGCNativeGodementDirectImageComparison
import CodexAIGCNativeRestrictionGodementResolution

/-!
# Coefficient restriction through the actual spatial Godement recursion

Candidate, not yet compiled. The quotient square is proved by the actual
cokernel projections. The iterated and degree squares use the original
restriction isomorphisms and the already specified recursive spatial maps.
No preservation of cokernels by spatial direct image is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison

open NativeModuleSheaves NativeSheafCoefficients

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Restriction of coefficients and spatial direct image commute
literally on the original sheaf morphisms. -/
theorem restrict_pushforward_map {X Y : TopCat} (f : X ⟶ Y)
    {A B : ModuleSheaf S X} (u : A ⟶ B) :
    (restrict Y φ).map ((TopCat.Sheaf.pushforward (ModuleCat S) f).map u) =
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map ((restrict X φ).map u) := rfl

/-- The actual quotient comparison square. Only coefficient restriction
is used to preserve the epimorphic cokernel projection. -/
theorem quotientMap_restrictScalars {X Y : TopCat} (f : X ⟶ Y)
    (A : ModuleSheaf S X) :
    (restrict Y φ).map (quotientMap S f A) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (restrictGodementQuotientIso X φ A).hom =
      (restrictGodementQuotientIso Y φ
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)).hom ≫
          quotientMap R f ((restrict X φ).obj A) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  let F := restrict Y φ
  let p := (quotientProjection S Y).app
    ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)
  let q := (quotientProjection S X).app A
  let a := (restrictGodementDegreeZeroIso X φ A).hom
  let b := (restrictGodementDegreeZeroIso Y φ
    ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)).hom
  let c := (restrictGodementQuotientIso X φ A).hom
  let d := (restrictGodementQuotientIso Y φ
    ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)).hom
  letI : Epi p := by
    dsimp only [p]
    rw [← godementAugmentationCokernelIso_projection Y S
      ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)]
    infer_instance
  letI : Epi (F.map p) := inferInstance
  have hp : p ≫ quotientMap S f A =
      degreeZeroMap S f A ≫ (TopCat.Sheaf.pushforward (ModuleCat S) f).map q :=
    quotientMap_projection S f A
  have hpush : F.map ((TopCat.Sheaf.pushforward (ModuleCat S) f).map q) =
      P.map ((restrict X φ).map q) := restrict_pushforward_map φ f q
  have hc : (restrict X φ).map q ≫ c =
      a ≫ (quotientProjection R X).app ((restrict X φ).obj A) :=
    restrictGodementQuotientIso_projection X φ A
  have hd : F.map p ≫ d = b ≫ (quotientProjection R Y).app
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((restrict X φ).obj A)) :=
    restrictGodementQuotientIso_projection Y φ
      ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)
  have hzero : F.map (degreeZeroMap S f A) ≫ P.map a =
      b ≫ degreeZeroMap R f ((restrict X φ).obj A) :=
    degreeZeroMap_restrictScalars φ f A
  have hpR : (quotientProjection R Y).app
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((restrict X φ).obj A)) ≫
      quotientMap R f ((restrict X φ).obj A) =
      degreeZeroMap R f ((restrict X φ).obj A) ≫
        P.map ((quotientProjection R X).app ((restrict X φ).obj A)) :=
    quotientMap_projection R f ((restrict X φ).obj A)
  apply (cancel_epi (F.map p)).1
  change F.map p ≫ (F.map (quotientMap S f A) ≫ P.map c) =
    F.map p ≫ (d ≫ quotientMap R f ((restrict X φ).obj A))
  calc
    F.map p ≫ (F.map (quotientMap S f A) ≫ P.map c) =
        F.map (p ≫ quotientMap S f A) ≫ P.map c := by
      rw [Functor.map_comp, Category.assoc]
    _ = (F.map (degreeZeroMap S f A) ≫
        F.map ((TopCat.Sheaf.pushforward (ModuleCat S) f).map q)) ≫ P.map c := by
      rw [hp, Functor.map_comp]
    _ = F.map (degreeZeroMap S f A) ≫ P.map ((restrict X φ).map q ≫ c) := by
      rw [hpush, Functor.map_comp, Category.assoc]
    _ = F.map (degreeZeroMap S f A) ≫
        P.map (a ≫ (quotientProjection R X).app ((restrict X φ).obj A)) := by
      rw [hc]
    _ = (F.map (degreeZeroMap S f A) ≫ P.map a) ≫
        P.map ((quotientProjection R X).app ((restrict X φ).obj A)) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (b ≫ degreeZeroMap R f ((restrict X φ).obj A)) ≫
        P.map ((quotientProjection R X).app ((restrict X φ).obj A)) := by
      rw [hzero]
    _ = b ≫ (quotientProjection R Y).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((restrict X φ).obj A)) ≫
          quotientMap R f ((restrict X φ).obj A) := by
      rw [Category.assoc, ← hpR]
    _ = F.map p ≫ (d ≫ quotientMap R f ((restrict X φ).obj A)) := by
      rw [← Category.assoc, ← hd, Category.assoc]

/-- Compatibility of the two actual iterated quotient comparisons,
proved by induction on their shared recursive definition. -/
theorem quotientIterMap_restrictScalars {X Y : TopCat} (f : X ⟶ Y)
    (A : ModuleSheaf S X) (n : ℕ) :
    (restrict Y φ).map (quotientIterMap S f A n) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          ((restrictGodementIterNatIso X φ n).hom.app A) =
      ((restrictGodementIterNatIso Y φ n).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)) ≫
          quotientIterMap R f ((restrict X φ).obj A) n := by
  induction n with
  | zero =>
      change (restrict Y φ).map
          (𝟙 ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (𝟙 ((restrict X φ).obj A)) =
        (𝟙 ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((restrict X φ).obj A))) ≫
          (𝟙 ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((restrict X φ).obj A)))
      rw [(restrict Y φ).map_id,
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map_id] <;> rfl
  | succ n ih =>
      let F := restrict Y φ
      let P := TopCat.Sheaf.pushforward (ModuleCat R) f
      let B := (quotientIterFunctor S X n).obj A
      let C := (quotientIterFunctor S Y n).obj
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)
      let a := (restrictGodementIterNatIso X φ n).hom.app A
      let b := (restrictGodementIterNatIso Y φ n).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)
      let u := quotientIterMap S f A n
      let v := quotientIterMap R f ((restrict X φ).obj A) n
      let c := (restrictGodementQuotientIso X φ B).hom
      let d := (restrictGodementQuotientIso Y φ C).hom
      let e := (restrictGodementQuotientIso Y φ
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj B)).hom
      let q := quotientMap R f ((quotientIterFunctor R X n).obj ((restrict X φ).obj A))
      have hi : F.map u ≫ P.map a = b ≫ v := ih
      have hq : F.map (quotientMap S f B) ≫ P.map c =
          e ≫ quotientMap R f ((restrict X φ).obj B) :=
        quotientMap_restrictScalars φ f B
      have hn := (restrictGodementQuotientNatIso Y φ).hom.naturality u
      change F.map ((quotientFunctor S Y).map u) ≫ e =
        d ≫ (quotientFunctor R Y).map (F.map u) at hn
      have ha := quotientMap_naturality_proved R f a
      change (quotientFunctor R Y).map (P.map a) ≫ q =
        quotientMap R f ((restrict X φ).obj B) ≫
          P.map ((quotientFunctor R X).map a) at ha
      change F.map ((quotientFunctor S Y).map u ≫ quotientMap S f B) ≫
          P.map (c ≫ (quotientFunctor R X).map a) =
        (d ≫ (quotientFunctor R Y).map b) ≫
          ((quotientFunctor R Y).map v ≫ q)
      calc
        F.map ((quotientFunctor S Y).map u ≫ quotientMap S f B) ≫
            P.map (c ≫ (quotientFunctor R X).map a) =
          F.map ((quotientFunctor S Y).map u) ≫
            (F.map (quotientMap S f B) ≫ P.map c) ≫
              P.map ((quotientFunctor R X).map a) := by
            simp only [Functor.map_comp, Category.assoc]
        _ = (F.map ((quotientFunctor S Y).map u) ≫ e) ≫
            (quotientMap R f ((restrict X φ).obj B) ≫
              P.map ((quotientFunctor R X).map a)) := by
            rw [hq] <;> simp only [Category.assoc]
        _ = (d ≫ (quotientFunctor R Y).map (F.map u)) ≫
            ((quotientFunctor R Y).map (P.map a) ≫ q) := by
            rw [hn, ← ha]
        _ = d ≫ (quotientFunctor R Y).map (F.map u ≫ P.map a) ≫ q := by
            simp only [Functor.map_comp, Category.assoc]
        _ = d ≫ (quotientFunctor R Y).map (b ≫ v) ≫ q := by rw [hi]
        _ = (d ≫ (quotientFunctor R Y).map b) ≫
            ((quotientFunctor R Y).map v ≫ q) := by
            simp only [Functor.map_comp, Category.assoc]

/-- Compatibility of the actual degree maps, with the original
restriction isomorphism on Godement terms. -/
theorem degreeMap_restrictScalars {X Y : TopCat} (f : X ⟶ Y)
    (A : ModuleSheaf S X) (n : ℕ) :
    (restrict Y φ).map (degreeMap S f A n) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          ((restrictGodementTermNatIso X φ n).hom.app A) =
      ((restrictGodementTermNatIso Y φ n).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)) ≫
          degreeMap R f ((restrict X φ).obj A) n := by
  let F := restrict Y φ
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  let B := (quotientIterFunctor S X n).obj A
  let C := (quotientIterFunctor S Y n).obj
    ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)
  let a := (restrictGodementIterNatIso X φ n).hom.app A
  let b := (restrictGodementIterNatIso Y φ n).hom.app
    ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)
  let u := quotientIterMap S f A n
  let v := quotientIterMap R f ((restrict X φ).obj A) n
  let c := (restrictGodementDegreeZeroIso X φ B).hom
  let d := (restrictGodementDegreeZeroIso Y φ C).hom
  let e := (restrictGodementDegreeZeroIso Y φ
    ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj B)).hom
  let q := degreeZeroMap R f
    ((quotientIterFunctor R X n).obj ((restrict X φ).obj A))
  have hi : F.map u ≫ P.map a = b ≫ v :=
    quotientIterMap_restrictScalars φ f A n
  have hq : F.map (degreeZeroMap S f B) ≫ P.map c =
      e ≫ degreeZeroMap R f ((restrict X φ).obj B) :=
    degreeZeroMap_restrictScalars φ f B
  have hn := (restrictGodementDegreeZeroNatIso Y φ).hom.naturality u
  change F.map ((degreeZeroFunctor S Y).map u) ≫ e =
    d ≫ (degreeZeroFunctor R Y).map (F.map u) at hn
  have ha := degreeZeroMap_naturality_proved R f a
  change (degreeZeroFunctor R Y).map (P.map a) ≫ q =
    degreeZeroMap R f ((restrict X φ).obj B) ≫
      P.map ((degreeZeroFunctor R X).map a) at ha
  change F.map ((degreeZeroFunctor S Y).map u ≫ degreeZeroMap S f B) ≫
      P.map (c ≫ (degreeZeroFunctor R X).map a) =
    (d ≫ (degreeZeroFunctor R Y).map b) ≫
      ((degreeZeroFunctor R Y).map v ≫ q)
  calc
    F.map ((degreeZeroFunctor S Y).map u ≫ degreeZeroMap S f B) ≫
        P.map (c ≫ (degreeZeroFunctor R X).map a) =
      F.map ((degreeZeroFunctor S Y).map u) ≫
        (F.map (degreeZeroMap S f B) ≫ P.map c) ≫
          P.map ((degreeZeroFunctor R X).map a) := by
        simp only [Functor.map_comp, Category.assoc]
    _ = (F.map ((degreeZeroFunctor S Y).map u) ≫ e) ≫
        (degreeZeroMap R f ((restrict X φ).obj B) ≫
          P.map ((degreeZeroFunctor R X).map a)) := by
        rw [hq] <;> simp only [Category.assoc]
    _ = (d ≫ (degreeZeroFunctor R Y).map (F.map u)) ≫
        ((degreeZeroFunctor R Y).map (P.map a) ≫ q) := by
        rw [hn, ← ha]
    _ = d ≫ (degreeZeroFunctor R Y).map (F.map u ≫ P.map a) ≫ q := by
        simp only [Functor.map_comp, Category.assoc]
    _ = d ≫ (degreeZeroFunctor R Y).map (b ≫ v) ≫ q := by rw [hi]
    _ = (d ≫ (degreeZeroFunctor R Y).map b) ≫
        ((degreeZeroFunctor R Y).map v ≫ q) := by
        simp only [Functor.map_comp, Category.assoc]

/-- The whole natural-degree resolution square is the componentwise
degree square for the already fixed chain maps and isomorphisms. -/
theorem resolutionMap_restrictScalars {X Y : TopCat} (f : X ⟶ Y)
    (A : ModuleSheaf S X) :
    ((restrict Y φ).mapHomologicalComplex (.up ℕ)).map (resolutionMap S f A) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).map
          (restrictGodementResolutionIso X φ A).hom =
      (restrictGodementResolutionIso Y φ
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)).hom ≫
          resolutionMap R f ((restrict X φ).obj A) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact degreeMap_restrictScalars φ f A n

end CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison

#print axioms CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison.quotientMap_restrictScalars
#print axioms CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison.quotientIterMap_restrictScalars
#print axioms CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison.degreeMap_restrictScalars
#print axioms CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison.resolutionMap_restrictScalars
