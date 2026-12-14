import CodexAIGCNativeGodementDirectImageComparison
import CodexAIGCNativeRestrictionGodementDegreeZero

/-!
# Actual coefficient restriction and the spatial degree-zero comparison

Candidate, not yet compiled. Every comparison is an existing specified
restriction, stalk, skyscraper, product, or spatial Godement comparison.
No commuting square is assumed. The final square is proved by evaluation
at every actual stalk coordinate of the pushed Godement product.

The two sheaf functors Res_Y ∘ f_* and f_* ∘ Res_X have definitionally
equal objects and maps: one postcomposes section modules and the other
precomposes opens. Integer/total complex presentations are a later layer.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison

open NativeModuleSheaves NativeSheafCoefficients

namespace CoefficientCompatibility

/-- Evaluation on an open containing the support point is natural in
the actual module underlying a skyscraper. -/
theorem skyscraper_map_section (R : Type) [CommRing R] {X : TopCat}
    (x : X) {M N : ModuleCat R} (u : M ⟶ N) (V : Opens X) (hx : x ∈ V) :
    (((skyscraperSheafFunctor (C := ModuleCat R) x).map u).hom.app (op V)) ≫
        (skyscraperSectionIso R N x V hx).hom =
      (skyscraperSectionIso R M x V hx).hom ≫ u := by
  simp [skyscraperSectionIso, skyscraperSheafFunctor, skyscraperPresheafFunctor,
    SkyscraperPresheafFunctor.map', hx, eqToHom_map]

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The existing restriction/skyscraper comparison is the identity
comparison of the original module on an open containing its point. -/
theorem restrictSkyscraperIso_section (X : TopCat) (x : X) (M : ModuleCat S)
    (V : Opens X) (hx : x ∈ V) :
    ((restrictSkyscraperIso X φ x M).hom.hom.app (op V)) ≫
        (skyscraperSectionIso R ((ModuleCat.restrictScalars φ).obj M) x V hx).hom =
      (ModuleCat.restrictScalars φ).map (skyscraperSectionIso S M x V hx).hom := by
  simp [restrictSkyscraperIso, skyscraperSectionIso, restrict, sheafCompose,
    skyscraperSheafFunctor, skyscraperPresheafFunctor, hx, eqToHom_map]

/-- At its support point, the actual point-functor comparison is the
canonical restriction/stalk comparison, under the section identifications. -/
theorem restrictGodementPointNatIso_section (X : TopCat) (A : ModuleSheaf S X)
    (x : X) (V : Opens X) (hx : x ∈ V) :
    (((restrictGodementPointNatIso X φ x).hom.app A).hom.app (op V)) ≫
        (skyscraperSectionIso R
          (TopCat.Presheaf.stalk ((restrict X φ).obj A).obj x) x V hx).hom =
      (ModuleCat.restrictScalars φ).map
          (skyscraperSectionIso S (TopCat.Presheaf.stalk A.obj x) x V hx).hom ≫
        (restrictStalkIso X φ A x).hom := by
  change
    (((restrictSkyscraperIso X φ x (TopCat.Presheaf.stalk A.obj x)).hom.hom.app
        (op V)) ≫
      (((skyscraperSheafFunctor (C := ModuleCat R) x).map
        (restrictStalkIso X φ A x).hom).hom.app (op V))) ≫
        (skyscraperSectionIso R
          (TopCat.Presheaf.stalk ((restrict X φ).obj A).obj x) x V hx).hom = _
  rw [Category.assoc, skyscraper_map_section, ← Category.assoc,
    restrictSkyscraperIso_section]

/-- Evaluation of the existing product comparison is computed from
its genuine projection formula; no normalization condition is an input. -/
@[reassoc]
theorem restrictGodementDegreeZeroIso_sectionEvaluation (X : TopCat)
    (A : ModuleSheaf S X) (V : Opens X) (x : X) (hx : x ∈ V) :
    ((restrictGodementDegreeZeroIso X φ A).hom.hom.app (op V)) ≫
        sectionEvaluation R ((restrict X φ).obj A) V x hx =
      (ModuleCat.restrictScalars φ).map (sectionEvaluation S A V x hx) ≫
        (restrictStalkIso X φ A x).hom := by
  let F := ModuleCat.restrictScalars φ
  let a := (restrictGodementDegreeZeroIso X φ A).hom.hom.app (op V)
  let pR := ((projection R X x).app ((restrict X φ).obj A)).hom.app (op V)
  let pS := ((projection S X x).app A).hom.app (op V)
  let t := ((restrictGodementPointNatIso X φ x).hom.app A).hom.app (op V)
  let kR := (skyscraperSectionIso R
    (TopCat.Presheaf.stalk ((restrict X φ).obj A).obj x) x V hx).hom
  let kS := (skyscraperSectionIso S (TopCat.Presheaf.stalk A.obj x) x V hx).hom
  let s := (restrictStalkIso X φ A x).hom
  have hR : sectionEvaluation R ((restrict X φ).obj A) V x hx = pR ≫ kR :=
    sectionEvaluation_projection R ((restrict X φ).obj A) V x hx
  have hS : sectionEvaluation S A V x hx = pS ≫ kS :=
    sectionEvaluation_projection S A V x hx
  have hp : a ≫ pR = F.map pS ≫ t :=
    congrArg
      (fun u : (restrict X φ).obj ((degreeZeroFunctor S X).obj A) ⟶
          (pointFunctor R X x).obj ((restrict X φ).obj A) => u.hom.app (op V))
      (restrictGodementDegreeZeroIso_projection X φ A x)
  have ht : t ≫ kR = F.map kS ≫ s :=
    restrictGodementPointNatIso_section φ X A x V hx
  change a ≫ sectionEvaluation R ((restrict X φ).obj A) V x hx =
    F.map (sectionEvaluation S A V x hx) ≫ s
  calc
    _ = a ≫ (pR ≫ kR) := congrArg (fun u => a ≫ u) hR
    _ = (a ≫ pR) ≫ kR := (Category.assoc a pR kR).symm
    _ = (F.map pS ≫ t) ≫ kR := congrArg (fun u => u ≫ kR) hp
    _ = F.map pS ≫ (t ≫ kR) := Category.assoc _ _ _
    _ = F.map pS ≫ (F.map kS ≫ s) := congrArg (fun u => F.map pS ≫ u) ht
    _ = (F.map pS ≫ F.map kS) ≫ s := (Category.assoc _ _ _).symm
    _ = F.map (pS ≫ kS) ≫ s := congrArg (fun u => u ≫ s) (F.map_comp pS kS).symm
    _ = F.map (sectionEvaluation S A V x hx) ≫ s :=
      congrArg (fun u => F.map u ≫ s) hS.symm

/-- Restriction of coefficients commutes with the actual spatial stalk
map. The proof uses the preserved stalk colimit and its original germs. -/
@[reassoc]
theorem stalkPushforward_restrict {X Y : TopCat} (f : X ⟶ Y)
    (A : ModuleSheaf S X) (x : X) :
    (ModuleCat.restrictScalars φ).map
        (TopCat.Presheaf.stalkPushforward (ModuleCat S) f A.obj x) ≫
      (restrictStalkIso X φ A x).hom =
    (restrictStalkIso Y φ ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)
      (f x)).hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat R) f ((restrict X φ).obj A).obj x := by
  let F := ModuleCat.restrictScalars φ
  let P : ModuleSheaf S Y := (TopCat.Sheaf.pushforward (ModuleCat S) f).obj A
  let D := (OpenNhds.inclusion (f x)).op ⋙ P.obj
  apply (isColimitOfPreserves (ModuleCat.restrictScalars φ)
    (colimit.isColimit D)).hom_ext
  intro W
  induction W with
  | op W =>
      obtain ⟨V, hx⟩ := W
      let U := Opens.comap f.hom V
      let gS := TopCat.Presheaf.germ P.obj V (f x) hx
      let gSX := TopCat.Presheaf.germ A.obj U x hx
      let gR := TopCat.Presheaf.germ ((restrict Y φ).obj P).obj V (f x) hx
      let gRX := TopCat.Presheaf.germ ((restrict X φ).obj A).obj U x hx
      let tS := TopCat.Presheaf.stalkPushforward (ModuleCat S) f A.obj x
      let tR := TopCat.Presheaf.stalkPushforward (ModuleCat R) f ((restrict X φ).obj A).obj x
      let sX := (restrictStalkIso X φ A x).hom
      let sY := (restrictStalkIso Y φ P (f x)).hom
      have hS : gS ≫ tS = gSX :=
        TopCat.Presheaf.stalkPushforward_germ (ModuleCat S) f A.obj V x hx
      have hR : gR ≫ tR = gRX :=
        TopCat.Presheaf.stalkPushforward_germ (ModuleCat R) f ((restrict X φ).obj A).obj V x hx
      have hX : F.map gSX ≫ sX = gRX := restrictStalkIso_germ X φ A U x hx
      have hY : F.map gS ≫ sY = gR := restrictStalkIso_germ Y φ P V (f x) hx
      change F.map gS ≫ (F.map tS ≫ sX) = F.map gS ≫ (sY ≫ tR)
      calc
        _ = (F.map gS ≫ F.map tS) ≫ sX := (Category.assoc _ _ _).symm
        _ = F.map (gS ≫ tS) ≫ sX :=
          congrArg (fun u => u ≫ sX) (F.map_comp gS tS).symm
        _ = F.map gSX ≫ sX := congrArg (fun u => F.map u ≫ sX) hS
        _ = gRX := hX
        _ = gR ≫ tR := hR.symm
        _ = (F.map gS ≫ sY) ≫ tR := congrArg (fun u => u ≫ tR) hY.symm
        _ = F.map gS ≫ (sY ≫ tR) := Category.assoc _ _ _

end CoefficientCompatibility

/-- The original spatial degree-zero Godement comparison commutes
with the original coefficient-restriction comparison, in the actual
cross-space direction needed for later resolved coface compatibility. -/
theorem degreeZeroMap_restrictScalars
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : TopCat} (f : X ⟶ Y) (A : ModuleSheaf S X) :
    (restrict Y φ).map (degreeZeroMap S f A) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (restrictGodementDegreeZeroIso X φ A).hom =
      (restrictGodementDegreeZeroIso Y φ
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)).hom ≫
          degreeZeroMap R f ((restrict X φ).obj A) := by
  apply degreeZeroPush_hom_ext R f ((restrict X φ).obj A)
  intro V x hx
  let F := ModuleCat.restrictScalars φ
  let P : ModuleSheaf S Y := (TopCat.Sheaf.pushforward (ModuleCat S) f).obj A
  let B : ModuleSheaf R X := (restrict X φ).obj A
  let U := Opens.comap f.hom V
  let aX := (restrictGodementDegreeZeroIso X φ A).hom.hom.app (op U)
  let aY := (restrictGodementDegreeZeroIso Y φ P).hom.hom.app (op V)
  let fS := (degreeZeroMap S f A).hom.app (op V)
  let fR := (degreeZeroMap R f B).hom.app (op V)
  let eSX := sectionEvaluation S A U x hx
  let eRX := sectionEvaluation R B U x hx
  let eSY := sectionEvaluation S P V (f x) hx
  let eRY := sectionEvaluation R ((restrict Y φ).obj P) V (f x) hx
  let tS := TopCat.Presheaf.stalkPushforward (ModuleCat S) f A.obj x
  let tR := TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj x
  let sX := (restrictStalkIso X φ A x).hom
  let sY := (restrictStalkIso Y φ P (f x)).hom
  have hX : aX ≫ eRX = F.map eSX ≫ sX :=
    CoefficientCompatibility.restrictGodementDegreeZeroIso_sectionEvaluation φ X A U x hx
  have hY : aY ≫ eRY = F.map eSY ≫ sY :=
    CoefficientCompatibility.restrictGodementDegreeZeroIso_sectionEvaluation φ Y P V (f x) hx
  have hS : fS ≫ eSX = eSY ≫ tS := degreeZeroMap_sectionEvaluation S f A V x hx
  have hR : fR ≫ eRX = eRY ≫ tR := degreeZeroMap_sectionEvaluation R f B V x hx
  have hT : F.map tS ≫ sX = sY ≫ tR :=
    CoefficientCompatibility.stalkPushforward_restrict φ f A x
  change (F.map fS ≫ aX) ≫ eRX = (aY ≫ fR) ≫ eRX
  calc
    _ = F.map fS ≫ (aX ≫ eRX) := Category.assoc _ _ _
    _ = F.map fS ≫ (F.map eSX ≫ sX) := congrArg (fun u => F.map fS ≫ u) hX
    _ = (F.map fS ≫ F.map eSX) ≫ sX := (Category.assoc _ _ _).symm
    _ = F.map (fS ≫ eSX) ≫ sX :=
      congrArg (fun u => u ≫ sX) (F.map_comp fS eSX).symm
    _ = F.map (eSY ≫ tS) ≫ sX := congrArg (fun u => F.map u ≫ sX) hS
    _ = (F.map eSY ≫ F.map tS) ≫ sX :=
      congrArg (fun u => u ≫ sX) (F.map_comp eSY tS)
    _ = F.map eSY ≫ (F.map tS ≫ sX) := Category.assoc _ _ _
    _ = F.map eSY ≫ (sY ≫ tR) := congrArg (fun u => F.map eSY ≫ u) hT
    _ = (F.map eSY ≫ sY) ≫ tR := (Category.assoc _ _ _).symm
    _ = (aY ≫ eRY) ≫ tR := congrArg (fun u => u ≫ tR) hY.symm
    _ = aY ≫ (eRY ≫ tR) := Category.assoc _ _ _
    _ = aY ≫ (fR ≫ eRX) := congrArg (fun u => aY ≫ u) hR.symm
    _ = (aY ≫ fR) ≫ eRX := (Category.assoc _ _ _).symm

end CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison

#print axioms CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison.CoefficientCompatibility.restrictGodementDegreeZeroIso_sectionEvaluation
#print axioms CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison.CoefficientCompatibility.stalkPushforward_restrict
#print axioms CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison.degreeZeroMap_restrictScalars
