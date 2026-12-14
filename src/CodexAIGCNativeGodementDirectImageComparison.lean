import CodexAIGCNativeGodementAugmentationNaturality
import CodexAIGCNativeGodementFamilyAdjunction
import CodexAIGCSheafPullbackStalk

/-!
# The actual Godement comparison for direct image

For a continuous map f : S ⟶ T, this module specifies the comparison
G_T(f_* A) ⟶ f_* G_S(A) between the existing Godement resolutions.
Its degree-zero map uses the actual pullback/stalk isomorphism, the
stalk/skyscraper counit at f(s), and the actual stalkPushforward map.
The higher components descend through the existing Godement cokernels.

Candidate proofs of the augmentation square, chain relation, naturality,
and strict identity/composition laws are integrated below in dependency
order. Their compilation and transitive axioms must be checked before
this source is installed as a replacement for the original module. Direct image is used as an additive functor; no preservation of
cokernels by f_* and no isomorphism assertion for the comparison is used.
Integer extension and geometric faces are handled by the Chapter-V
module importing this one. Total-complex comparison is a later step.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
attribute [local instance] Classical.propDecidable

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison

variable (R : Type) [CommRing R]

/-- Direct image is additive by its actual componentwise definition.
This small instance also supplies preservation of zero morphisms. -/
instance directImageAdditive {S T : TopCat} (f : S ⟶ T) :
    (TopCat.Sheaf.pushforward (ModuleCat R) f).Additive where
  map_add := by intros; rfl

/-- Evaluation at the chosen point of the actual product of skyscrapers,
followed by the stalk/skyscraper counit. -/
def stalkEvaluation {X : TopCat} (A : SheafCategory R X) (x : X) :
    (TopCat.Sheaf.forget (ModuleCat R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj
        ((degreeZeroFunctor R X).obj A) ⟶
    (TopCat.Sheaf.forget (ModuleCat R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj A :=
  (TopCat.Sheaf.forget (ModuleCat R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map
        ((projection R X x).app A) ≫
    (stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).counit.app
      ((TopCat.Sheaf.forget (ModuleCat R) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj A)

/-- The prescribed map on the s-th stalk of f⁻¹ G⁰_T(f_* A). -/
def degreeZeroAdjointComponent {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) (s : S) :
    TopCat.Presheaf.stalk
      ((TopCat.Sheaf.pullback (ModuleCat R) f).obj
        ((degreeZeroFunctor R T).obj
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A))).obj s ⟶
      TopCat.Presheaf.stalk A.obj s :=
  (CodexAIGC.SheafPullbackStalk.iso R f
    ((degreeZeroFunctor R T).obj
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)) s).hom ≫
    stalkEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) (f s) ≫
    TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s

/-- Assemble the specified stalk maps using the actual skyscraper
adjunctions and the product defining degreeZeroFunctor. -/
def degreeZeroAdjoint {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    (TopCat.Sheaf.pullback (ModuleCat R) f).obj
      ((degreeZeroFunctor R T).obj
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)) ⟶
      (degreeZeroFunctor R S).obj A :=
  Pi.lift (f := fun s : S => (pointFunctor R S s).obj A)
    (fun s => (stalkSkyscraperSheafAdjunction (C := ModuleCat R) s).homEquiv
      _ (TopCat.Presheaf.stalk A.obj s) (degreeZeroAdjointComponent R f A s)) ≫
    (piObjIso (pointFunctor R S) A).inv

/-- The actual degree-zero direct-image comparison, obtained by
transposing the preceding prescribed product map. -/
def degreeZeroMap {S T : TopCat} (f : S ⟶ T) (A : SheafCategory R S) :
    (degreeZeroFunctor R T).obj
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ⟶
    (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
      ((degreeZeroFunctor R S).obj A) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).homEquiv
    _ _ (degreeZeroAdjoint R f A)

theorem degreeZeroMap_adjoint {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).homEquiv
      _ _).symm (degreeZeroMap R f A) = degreeZeroAdjoint R f A :=
  Equiv.symm_apply_apply _ _

@[reassoc]
theorem degreeZeroAdjoint_projection {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) (s : S) :
    degreeZeroAdjoint R f A ≫ (projection R S s).app A =
      (stalkSkyscraperSheafAdjunction (C := ModuleCat R) s).homEquiv
        _ (TopCat.Presheaf.stalk A.obj s) (degreeZeroAdjointComponent R f A s) := by
  simp only [degreeZeroAdjoint, projection, Category.assoc,
    piObjIso_inv_comp_π, Pi.lift_π]

/- BEGIN INTEGRATED HELPERS: actual section normalization and degree-zero coherence -/
private abbrev stalkF (X : TopCat) (x : X) :=
  TopCat.Sheaf.forget (ModuleCat R) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat R) x

/-- The germ formula with the actual sheaf-stalk functor kept in the
same presentation as the Godement comparison. -/
@[reassoc]
theorem sheaf_stalk_map_germ {X : TopCat} {A B : SheafCategory R X}
    (u : A ⟶ B) (V : Opens X) (x : X) (hx : x ∈ V) :
    TopCat.Presheaf.germ A.obj V x hx ≫ (stalkF R X x).map u =
      u.hom.app (op V) ≫ TopCat.Presheaf.germ B.obj V x hx :=
  TopCat.Presheaf.stalkFunctor_map_germ V x hx u.hom

/-- On an open containing its support point, the actual skyscraper has
the original module as its section object. -/
def skyscraperSectionIso {X : TopCat} (M : ModuleCat R) (x : X)
    (V : Opens X) (hx : x ∈ V) :
    ((skyscraperSheafFunctor (C := ModuleCat R) x).obj M).obj.obj (op V) ≅ M :=
  eqToIso (by
    change (if x ∈ V then M else terminal (ModuleCat R)) = M
    exact if_pos hx)

@[reassoc]
theorem skyscraper_germ_counit {X : TopCat} (M : ModuleCat R) (x : X)
    (V : Opens X) (hx : x ∈ V) :
    TopCat.Presheaf.germ
        ((skyscraperSheafFunctor (C := ModuleCat R) x).obj M).obj V x hx ≫
      (stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).counit.app M =
        (skyscraperSectionIso R M x V hx).hom := by
  change (skyscraperPresheaf x M).germ V x hx ≫
      (skyscraperPresheafStalkOfSpecializes x M specializes_rfl).hom =
    eqToHom (if_pos hx)
  exact germ_skyscraperPresheafStalkOfSpecializes_hom x M specializes_rfl V hx

/-- The actual stalk/skyscraper transpose has its prescribed section value. -/
@[reassoc]
theorem skyscraperHomEquiv_section {X : TopCat} (B : SheafCategory R X)
    (M : ModuleCat R) (x : X) (b : (stalkF R X x).obj B ⟶ M)
    (V : Opens X) (hx : x ∈ V) :
    (((stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).homEquiv B M b).hom.app
        (op V)) ≫ (skyscraperSectionIso R M x V hx).hom =
      TopCat.Presheaf.germ B.obj V x hx ≫ b := by
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat R) x
  let w := adj.homEquiv B M b
  have hw : (stalkF R X x).map w ≫ adj.counit.app M = b := by
    simpa only [Adjunction.homEquiv_counit] using
      (adj.homEquiv B M).symm_apply_apply b
  change w.hom.app (op V) ≫ (skyscraperSectionIso R M x V hx).hom = _
  calc
    w.hom.app (op V) ≫ (skyscraperSectionIso R M x V hx).hom =
        w.hom.app (op V) ≫
          (TopCat.Presheaf.germ
            ((skyscraperSheafFunctor (C := ModuleCat R) x).obj M).obj V x hx ≫
              adj.counit.app M) :=
      congrArg (fun t => w.hom.app (op V) ≫ t)
        (skyscraper_germ_counit R M x V hx).symm
    _ = (w.hom.app (op V) ≫ TopCat.Presheaf.germ
        ((skyscraperSheafFunctor (C := ModuleCat R) x).obj M).obj V x hx) ≫
          adj.counit.app M := (Category.assoc _ _ _).symm
    _ = (TopCat.Presheaf.germ B.obj V x hx ≫ (stalkF R X x).map w) ≫
        adj.counit.app M :=
      congrArg (fun t => t ≫ adj.counit.app M)
        (sheaf_stalk_map_germ R w V x hx).symm
    _ = TopCat.Presheaf.germ B.obj V x hx ≫
        ((stalkF R X x).map w ≫ adj.counit.app M) := Category.assoc _ _ _
    _ = TopCat.Presheaf.germ B.obj V x hx ≫ b :=
      congrArg (fun t => TopCat.Presheaf.germ B.obj V x hx ≫ t) hw

@[reassoc]
theorem stalkEvaluation_augmentation {X : TopCat} (A : SheafCategory R X) (x : X) :
    (stalkF R X x).map ((augmentation R X).app A) ≫ stalkEvaluation R A x = 𝟙 _ := by
  dsimp only [stalkEvaluation]
  rw [← Category.assoc, ← Functor.map_comp, augmentation_projection_app]
  exact (stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).left_triangle_components A

@[reassoc]
theorem stalkEvaluation_naturality {X : TopCat} {A B : SheafCategory R X}
    (u : A ⟶ B) (x : X) :
    (stalkF R X x).map ((degreeZeroFunctor R X).map u) ≫ stalkEvaluation R B x =
      stalkEvaluation R A x ≫ (stalkF R X x).map u := by
  dsimp only [stalkEvaluation]
  rw [← Category.assoc, ← Functor.map_comp, (projection R X x).naturality,
    Functor.map_comp, Category.assoc]
  simpa only [pointFunctor, stalkF, Functor.comp_map, Functor.id_map, Category.assoc] using
    congrArg
      (fun k => (stalkF R X x).map ((projection R X x).app A) ≫ k)
      ((stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).counit.naturality
        ((stalkF R X x).map u))

/-- The x-th actual stalk coordinate of a section of D⁰A. -/
def sectionEvaluation {X : TopCat} (A : SheafCategory R X)
    (V : Opens X) (x : X) (hx : x ∈ V) :
    ((degreeZeroFunctor R X).obj A).obj.obj (op V) ⟶ (stalkF R X x).obj A :=
  TopCat.Presheaf.germ ((degreeZeroFunctor R X).obj A).obj V x hx ≫
    stalkEvaluation R A x

@[reassoc]
theorem sectionEvaluation_projection {X : TopCat} (A : SheafCategory R X)
    (V : Opens X) (x : X) (hx : x ∈ V) :
    sectionEvaluation R A V x hx =
      ((projection R X x).app A).hom.app (op V) ≫
        (skyscraperSectionIso R ((stalkF R X x).obj A) x V hx).hom := by
  calc
    sectionEvaluation R A V x hx =
        (TopCat.Presheaf.germ ((degreeZeroFunctor R X).obj A).obj V x hx ≫
          (stalkF R X x).map ((projection R X x).app A)) ≫
            (stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).counit.app
              ((stalkF R X x).obj A) := (Category.assoc _ _ _).symm
    _ = (((projection R X x).app A).hom.app (op V) ≫
        TopCat.Presheaf.germ ((pointFunctor R X x).obj A).obj V x hx) ≫
          (stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).counit.app
            ((stalkF R X x).obj A) :=
      congrArg
        (fun t => t ≫ (stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).counit.app
          ((stalkF R X x).obj A))
        (sheaf_stalk_map_germ R ((projection R X x).app A) V x hx)
    _ = ((projection R X x).app A).hom.app (op V) ≫
        (TopCat.Presheaf.germ ((pointFunctor R X x).obj A).obj V x hx ≫
          (stalkSkyscraperSheafAdjunction (C := ModuleCat R) x).counit.app
            ((stalkF R X x).obj A)) := Category.assoc _ _ _
    _ = _ := congrArg
      (fun t => ((projection R X x).app A).hom.app (op V) ≫ t)
      (skyscraper_germ_counit R ((stalkF R X x).obj A) x V hx)

@[reassoc]
theorem sectionEvaluation_augmentation {X : TopCat} (A : SheafCategory R X)
    (V : Opens X) (x : X) (hx : x ∈ V) :
    ((augmentation R X).app A).hom.app (op V) ≫ sectionEvaluation R A V x hx =
      TopCat.Presheaf.germ A.obj V x hx := by
  calc
    ((augmentation R X).app A).hom.app (op V) ≫ sectionEvaluation R A V x hx =
        (((augmentation R X).app A).hom.app (op V) ≫
          TopCat.Presheaf.germ ((degreeZeroFunctor R X).obj A).obj V x hx) ≫
            stalkEvaluation R A x := (Category.assoc _ _ _).symm
    _ = (TopCat.Presheaf.germ A.obj V x hx ≫
        (stalkF R X x).map ((augmentation R X).app A)) ≫ stalkEvaluation R A x :=
      congrArg (fun t => t ≫ stalkEvaluation R A x)
        (sheaf_stalk_map_germ R ((augmentation R X).app A) V x hx).symm
    _ = TopCat.Presheaf.germ A.obj V x hx ≫
        ((stalkF R X x).map ((augmentation R X).app A) ≫ stalkEvaluation R A x) :=
      Category.assoc _ _ _
    _ = TopCat.Presheaf.germ A.obj V x hx ≫ 𝟙 _ :=
      congrArg (fun t => TopCat.Presheaf.germ A.obj V x hx ≫ t)
        (stalkEvaluation_augmentation R A x)
    _ = _ := Category.comp_id _

@[reassoc]
theorem sectionEvaluation_naturality {X : TopCat} {A B : SheafCategory R X}
    (u : A ⟶ B) (V : Opens X) (x : X) (hx : x ∈ V) :
    ((degreeZeroFunctor R X).map u).hom.app (op V) ≫
        sectionEvaluation R B V x hx =
      sectionEvaluation R A V x hx ≫ (stalkF R X x).map u := by
  calc
    ((degreeZeroFunctor R X).map u).hom.app (op V) ≫ sectionEvaluation R B V x hx =
        (((degreeZeroFunctor R X).map u).hom.app (op V) ≫
          TopCat.Presheaf.germ ((degreeZeroFunctor R X).obj B).obj V x hx) ≫
            stalkEvaluation R B x := (Category.assoc _ _ _).symm
    _ = (TopCat.Presheaf.germ ((degreeZeroFunctor R X).obj A).obj V x hx ≫
        (stalkF R X x).map ((degreeZeroFunctor R X).map u)) ≫ stalkEvaluation R B x :=
      congrArg (fun t => t ≫ stalkEvaluation R B x)
        (sheaf_stalk_map_germ R ((degreeZeroFunctor R X).map u) V x hx).symm
    _ = TopCat.Presheaf.germ ((degreeZeroFunctor R X).obj A).obj V x hx ≫
        ((stalkF R X x).map ((degreeZeroFunctor R X).map u) ≫ stalkEvaluation R B x) :=
      Category.assoc _ _ _
    _ = TopCat.Presheaf.germ ((degreeZeroFunctor R X).obj A).obj V x hx ≫
        (stalkEvaluation R A x ≫ (stalkF R X x).map u) :=
      congrArg (fun t =>
        TopCat.Presheaf.germ ((degreeZeroFunctor R X).obj A).obj V x hx ≫ t)
        (stalkEvaluation_naturality R u x)
    _ = _ := (Category.assoc _ _ _).symm

/-- Equality into the pushed actual Godement product can be checked at
every support point belonging to the inverse-image open. -/
theorem degreeZeroPush_hom_ext {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) {B : SheafCategory R T}
    {u v : B ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
      ((degreeZeroFunctor R S).obj A)}
    (h : ∀ (V : Opens T) (s : S) (hs : f s ∈ V),
      u.hom.app (op V) ≫ sectionEvaluation R A (Opens.comap f.hom V) s hs =
      v.hom.app (op V) ≫ sectionEvaluation R A (Opens.comap f.hom V) s hs) : u = v := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : P.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  apply (cancel_mono (P.map (piObjIso (pointFunctor R S) A).hom)).1
  let D := Discrete.functor (fun s : S => (pointFunctor R S s).obj A)
  apply (isLimitOfPreserves P (limit.isLimit D)).hom_ext
  rintro ⟨s⟩
  have hp : u ≫ P.map ((projection R S s).app A) =
      v ≫ P.map ((projection R S s).app A) := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    change u.hom.app V ≫ ((projection R S s).app A).hom.app
        (op (Opens.comap f.hom V.unop)) =
      v.hom.app V ≫ ((projection R S s).app A).hom.app
        (op (Opens.comap f.hom V.unop))
    by_cases hs : f s ∈ V.unop
    · apply (cancel_mono (skyscraperSectionIso R ((stalkF R S s).obj A)
        s (Opens.comap f.hom V.unop) hs).hom).1
      simpa only [sectionEvaluation_projection, Category.assoc] using h V.unop s hs
    · exact (isTerminalSkyscraperSheafObjObjOfNotMem
        (A := (stalkF R S s).obj A) (p₀ := s)
        (U := op (Opens.comap f.hom V.unop)) hs).hom_ext _ _
  change (u ≫ P.map (piObjIso (pointFunctor R S) A).hom) ≫
      P.map (Pi.π (fun s : S => (pointFunctor R S s).obj A) s) =
    (v ≫ P.map (piObjIso (pointFunctor R S) A).hom) ≫
      P.map (Pi.π (fun s : S => (pointFunctor R S s).obj A) s)
  simpa only [Category.assoc, ← Functor.map_comp, piObjIso_hom_comp_π,
    projection] using hp

/-- The prescribed comparison sends its f(s)-coordinate through the
actual stalkPushforward map. This is proved from its original definition. -/
@[reassoc]
theorem degreeZeroMap_sectionEvaluation {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) (V : Opens T) (s : S) (hs : f s ∈ V) :
    (degreeZeroMap R f A).hom.app (op V) ≫
        sectionEvaluation R A (Opens.comap f.hom V) s hs =
      sectionEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)
        V (f s) hs ≫ TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s := by
  let D := (degreeZeroFunctor R T).obj
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)
  let B := (TopCat.Sheaf.pullback (ModuleCat R) f).obj D
  let U := Opens.comap f.hom V
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app D
  let a := degreeZeroAdjoint R f A
  let χ := degreeZeroAdjointComponent R f A s
  let M := (stalkF R S s).obj A
  calc
    (degreeZeroMap R f A).hom.app (op V) ≫ sectionEvaluation R A U s hs =
        η.hom.app (op V) ≫
          (a ≫ (projection R S s).app A).hom.app (op U) ≫
          (skyscraperSectionIso R M s U hs).hom := by
      rw [sectionEvaluation_projection]
      dsimp only [degreeZeroMap]
      rw [Adjunction.homEquiv_unit]
      change (η.hom.app (op V) ≫ a.hom.app (op U)) ≫
          (((projection R S s).app A).hom.app (op U) ≫ _) = _
      simp only [Category.assoc] <;> rfl
    _ = η.hom.app (op V) ≫
        (((stalkSkyscraperSheafAdjunction (C := ModuleCat R) s).homEquiv B M χ).hom.app
          (op U)) ≫ (skyscraperSectionIso R M s U hs).hom := by
      rw [degreeZeroAdjoint_projection] <;> rfl
    _ = η.hom.app (op V) ≫ TopCat.Presheaf.germ B.obj U s hs ≫ χ := by
      rw [skyscraperHomEquiv_section]
    _ = (η.hom.app (op V) ≫ TopCat.Presheaf.germ B.obj U s hs ≫
          (CodexAIGC.SheafPullbackStalk.iso R f D s).hom) ≫
        stalkEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) (f s) ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s := by
      simp only [χ, degreeZeroAdjointComponent, D, B, Category.assoc]
    _ = TopCat.Presheaf.germ D.obj V (f s) hs ≫
        stalkEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) (f s) ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s := by
      rw [CodexAIGC.SheafPullbackStalk.germ_normalized]
    _ = sectionEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)
        V (f s) hs ≫ TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s := by
      simp only [sectionEvaluation, D, Category.assoc]

@[reassoc]
theorem stalkPushforward_naturality_proved {S T : TopCat} (f : S ⟶ T)
    {A B : SheafCategory R S} (u : A ⟶ B) (s : S) :
    (stalkF R T (f s)).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj s =
      TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s ≫
        (stalkF R S s).map u := by
  apply TopCat.Presheaf.stalk_hom_ext
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A).obj
  intro V hs
  let U := Opens.comap f.hom V
  have hA :
      TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A).obj
          V (f s) hs ≫ TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s =
        TopCat.Presheaf.germ A.obj U s hs :=
    TopCat.Presheaf.stalkPushforward_germ (ModuleCat R) f A.obj V s hs
  have hB :
      TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj B).obj
          V (f s) hs ≫ TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj s =
        TopCat.Presheaf.germ B.obj U s hs :=
    TopCat.Presheaf.stalkPushforward_germ (ModuleCat R) f B.obj V s hs
  have hT :
      TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A).obj
          V (f s) hs ≫
        (stalkF R T (f s)).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) =
      u.hom.app (op U) ≫
        TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj B).obj
          V (f s) hs :=
    sheaf_stalk_map_germ R ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u)
      V (f s) hs
  calc
    _ = (TopCat.Presheaf.germ
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A).obj V (f s) hs ≫
        (stalkF R T (f s)).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u)) ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj s :=
      (Category.assoc _ _ _).symm
    _ = (u.hom.app (op U) ≫ TopCat.Presheaf.germ
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj B).obj V (f s) hs) ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj s :=
      congrArg (fun t => t ≫ TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj s) hT
    _ = u.hom.app (op U) ≫
        (TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj B).obj
          V (f s) hs ≫ TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj s) :=
      Category.assoc _ _ _
    _ = u.hom.app (op U) ≫ TopCat.Presheaf.germ B.obj U s hs :=
      congrArg (fun t => u.hom.app (op U) ≫ t) hB
    _ = TopCat.Presheaf.germ A.obj U s hs ≫ (stalkF R S s).map u :=
      (sheaf_stalk_map_germ R u U s hs).symm
    _ = (TopCat.Presheaf.germ
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A).obj V (f s) hs ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s) ≫
            (stalkF R S s).map u :=
      congrArg (fun t => t ≫ (stalkF R S s).map u) hA.symm
    _ = _ := Category.assoc _ _ _

theorem stalkPushforward_identity_proved (S : TopCat) (A : SheafCategory R S) (s : S) :
    TopCat.Presheaf.stalkPushforward (ModuleCat R) (𝟙 S) A.obj s = 𝟙 _ := by
  apply TopCat.Presheaf.stalk_hom_ext A.obj
  intro V hs
  change TopCat.Presheaf.germ A.obj V s hs ≫
      TopCat.Presheaf.stalkPushforward (ModuleCat R) (𝟙 S) A.obj s =
    TopCat.Presheaf.germ A.obj V s hs ≫ 𝟙 (TopCat.Presheaf.stalk A.obj s)
  have h : TopCat.Presheaf.germ A.obj V s hs ≫
      TopCat.Presheaf.stalkPushforward (ModuleCat R) (𝟙 S) A.obj s =
    TopCat.Presheaf.germ A.obj V s hs :=
    TopCat.Presheaf.stalkPushforward_germ (ModuleCat R) (𝟙 S) A.obj V s hs
  exact h.trans (Category.comp_id _).symm

/-- Actual augmentation compatibility, derived from the section formula. -/
@[reassoc]
theorem degreeZeroMap_augmentation_proved {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    (augmentation R T).app ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
      degreeZeroMap R f A =
    (TopCat.Sheaf.pushforward (ModuleCat R) f).map ((augmentation R S).app A) := by
  apply degreeZeroPush_hom_ext R f A
  intro V s hs
  change (((augmentation R T).app
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)).hom.app (op V) ≫
      (degreeZeroMap R f A).hom.app (op V)) ≫
      sectionEvaluation R A (Opens.comap f.hom V) s hs =
    ((augmentation R S).app A).hom.app (op (Opens.comap f.hom V)) ≫
      sectionEvaluation R A (Opens.comap f.hom V) s hs
  rw [Category.assoc, degreeZeroMap_sectionEvaluation, ← Category.assoc,
    sectionEvaluation_augmentation, sectionEvaluation_augmentation]
  exact TopCat.Presheaf.stalkPushforward_germ (ModuleCat R) f A.obj V s hs

@[reassoc]
theorem degreeZeroMap_naturality_proved {S T : TopCat} (f : S ⟶ T)
    {A B : SheafCategory R S} (u : A ⟶ B) :
    (degreeZeroFunctor R T).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
      degreeZeroMap R f B =
    degreeZeroMap R f A ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map ((degreeZeroFunctor R S).map u) := by
  apply degreeZeroPush_hom_ext R f B
  intro V s hs
  change (((degreeZeroFunctor R T).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u)).hom.app (op V) ≫
      (degreeZeroMap R f B).hom.app (op V)) ≫
      sectionEvaluation R B (Opens.comap f.hom V) s hs =
    ((degreeZeroMap R f A).hom.app (op V) ≫
      ((degreeZeroFunctor R S).map u).hom.app (op (Opens.comap f.hom V))) ≫
      sectionEvaluation R B (Opens.comap f.hom V) s hs
  simp only [Category.assoc]
  rw [degreeZeroMap_sectionEvaluation, sectionEvaluation_naturality,
    ← Category.assoc, sectionEvaluation_naturality, Category.assoc,
    stalkPushforward_naturality_proved]
  rw [← Category.assoc, ← degreeZeroMap_sectionEvaluation] <;>
    simp only [Category.assoc]

@[simp]
theorem degreeZeroMap_id_proved (S : TopCat) (A : SheafCategory R S) :
    degreeZeroMap R (𝟙 S) A = 𝟙 ((degreeZeroFunctor R S).obj A) := by
  apply degreeZeroPush_hom_ext R (𝟙 S) A
  intro V s hs
  change (degreeZeroMap R (𝟙 S) A).hom.app (op V) ≫
    sectionEvaluation R A V s hs = 𝟙 _ ≫ sectionEvaluation R A V s hs
  have h : (degreeZeroMap R (𝟙 S) A).hom.app (op V) ≫
      sectionEvaluation R A V s hs = sectionEvaluation R A V s hs ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat R) (𝟙 S) A.obj s :=
    degreeZeroMap_sectionEvaluation R (𝟙 S) A V s hs
  calc
    _ = sectionEvaluation R A V s hs ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat R) (𝟙 S) A.obj s := h
    _ = sectionEvaluation R A V s hs ≫ 𝟙 _ :=
      congrArg (fun t => sectionEvaluation R A V s hs ≫ t)
        (stalkPushforward_identity_proved R S A s)
    _ = sectionEvaluation R A V s hs := Category.comp_id _
    _ = _ := (Category.id_comp _).symm

theorem degreeZeroMap_comp_proved {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (A : SheafCategory R S) :
    degreeZeroMap R (f ≫ g) A =
      degreeZeroMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (degreeZeroMap R f A) := by
  apply degreeZeroPush_hom_ext R (f ≫ g) A
  intro V s hs
  let W := Opens.comap g.hom V
  let P := (TopCat.Sheaf.pushforward (ModuleCat R) f).obj A
  have hf := degreeZeroMap_sectionEvaluation R f A W s hs
  have hg := degreeZeroMap_sectionEvaluation R g P V (f s) hs
  have hgf :
      (degreeZeroMap R (f ≫ g) A).hom.app (op V) ≫
          sectionEvaluation R A (Opens.comap f.hom W) s hs =
        sectionEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj P)
          V (g (f s)) hs ≫
            TopCat.Presheaf.stalkPushforward (ModuleCat R) (f ≫ g) A.obj s :=
    degreeZeroMap_sectionEvaluation R (f ≫ g) A V s hs
  have hc : TopCat.Presheaf.stalkPushforward (ModuleCat R) (f ≫ g) A.obj s =
      TopCat.Presheaf.stalkPushforward (ModuleCat R) g P.obj (f s) ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s :=
    TopCat.Presheaf.stalkPushforward.comp (C := ModuleCat R) A.obj f g s
  change (degreeZeroMap R (f ≫ g) A).hom.app (op V) ≫
      sectionEvaluation R A (Opens.comap f.hom W) s hs =
    ((degreeZeroMap R g P).hom.app (op V) ≫
      (degreeZeroMap R f A).hom.app (op W)) ≫
      sectionEvaluation R A (Opens.comap f.hom W) s hs
  calc
    _ = sectionEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj P)
        V (g (f s)) hs ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) (f ≫ g) A.obj s := hgf
    _ = sectionEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj P)
        V (g (f s)) hs ≫
          (TopCat.Presheaf.stalkPushforward (ModuleCat R) g P.obj (f s) ≫
            TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s) :=
      congrArg (fun t => sectionEvaluation R
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj P) V (g (f s)) hs ≫ t) hc
    _ = (sectionEvaluation R ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj P)
        V (g (f s)) hs ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) g P.obj (f s)) ≫
            TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s :=
      (Category.assoc _ _ _).symm
    _ = ((degreeZeroMap R g P).hom.app (op V) ≫
        sectionEvaluation R P W (f s) hs) ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s :=
      congrArg (fun t => t ≫ TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s)
        hg.symm
    _ = (degreeZeroMap R g P).hom.app (op V) ≫
        (sectionEvaluation R P W (f s) hs ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) f A.obj s) :=
      Category.assoc _ _ _
    _ = (degreeZeroMap R g P).hom.app (op V) ≫
        ((degreeZeroMap R f A).hom.app (op W) ≫
          sectionEvaluation R A (Opens.comap f.hom W) s hs) :=
      congrArg (fun t => (degreeZeroMap R g P).hom.app (op V) ≫ t) hf.symm
    _ = _ := (Category.assoc _ _ _).symm

/- END INTEGRATED HELPERS: actual section normalization and degree-zero coherence -/

/-- Compatibility with the existing Godement augmentation. Its proof
must use the stalk normalization of the two genuine adjunctions. -/
@[reassoc]
theorem degreeZeroMap_augmentation {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    (augmentation R T).app ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
      degreeZeroMap R f A =
    (TopCat.Sheaf.pushforward (ModuleCat R) f).map ((augmentation R S).app A) := by
  exact degreeZeroMap_augmentation_proved R f A

theorem degreeZeroMap_quotient_zero {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    (augmentation R T).app ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
      (degreeZeroMap R f A ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          ((quotientProjection R S).app A)) = 0 := by
  rw [← Category.assoc, degreeZeroMap_augmentation, ← Functor.map_comp]
  have hz : (augmentation R S).app A ≫ (quotientProjection R S).app A = 0 :=
    NatTrans.congr_app (cokernel.condition (augmentation R S)) A
  rw [hz, Functor.map_zero]

/-- Descend through the actual evaluated Godement cokernel. The existing
short-exact sequence supplies its universal property. -/
def quotientMap {S T : TopCat} (f : S ⟶ T) (A : SheafCategory R S) :
    (quotientFunctor R T).obj
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ⟶
    (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
      ((quotientFunctor R S).obj A) :=
  (augmentationQuotientEvaluatedShortComplex_shortExact R T
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)).gIsCokernel.desc
      (CokernelCofork.ofπ
        (degreeZeroMap R f A ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) f).map
            ((quotientProjection R S).app A))
        (degreeZeroMap_quotient_zero R f A))

@[reassoc]
theorem quotientMap_projection {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    (quotientProjection R T).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫ quotientMap R f A =
      degreeZeroMap R f A ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          ((quotientProjection R S).app A) := by
  exact (augmentationQuotientEvaluatedShortComplex_shortExact R T
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)).gIsCokernel.fac
      (CokernelCofork.ofπ
        (degreeZeroMap R f A ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) f).map
            ((quotientProjection R S).app A))
        (degreeZeroMap_quotient_zero R f A)) WalkingParallelPair.one

/- BEGIN INTEGRATED HELPERS: actual quotient coherence -/
@[reassoc]
theorem quotientMap_naturality_proved {S T : TopCat} (f : S ⟶ T)
    {A B : SheafCategory R S} (u : A ⟶ B) :
    (quotientFunctor R T).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
        quotientMap R f B =
      quotientMap R f A ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map ((quotientFunctor R S).map u) := by
  apply (cancel_epi ((quotientProjection R T).app
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A))).1
  rw [← Category.assoc, ← (quotientProjection R T).naturality,
    Category.assoc, quotientMap_projection,
    ← Category.assoc, degreeZeroMap_naturality_proved,
    Category.assoc, ← Functor.map_comp,
    (quotientProjection R S).naturality, Functor.map_comp,
    ← Category.assoc, ← Category.assoc, quotientMap_projection]

@[simp]
theorem quotientMap_id_proved (S : TopCat) (A : SheafCategory R S) :
    quotientMap R (𝟙 S) A = 𝟙 ((quotientFunctor R S).obj A) := by
  apply (cancel_epi ((quotientProjection R S).app A)).1
  have h := quotientMap_projection R (𝟙 S) A
  change (quotientProjection R S).app A ≫ quotientMap R (𝟙 S) A =
    degreeZeroMap R (𝟙 S) A ≫ (quotientProjection R S).app A at h
  exact h.trans ((congrArg
    (fun u : (degreeZeroFunctor R S).obj A ⟶ (degreeZeroFunctor R S).obj A =>
      u ≫ (quotientProjection R S).app A)
    (degreeZeroMap_id_proved R S A)).trans (by
      simp only [Category.id_comp, Category.comp_id]))

theorem quotientMap_comp_proved {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (A : SheafCategory R S) :
    quotientMap R (f ≫ g) A =
      quotientMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (quotientMap R f A) := by
  apply (cancel_epi ((quotientProjection R U).app
    ((TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).obj A))).1
  calc
    _ = degreeZeroMap R (f ≫ g) A ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).map
          ((quotientProjection R S).app A) := quotientMap_projection R (f ≫ g) A
    _ = (degreeZeroMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) g).map (degreeZeroMap R f A)) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).map
            ((quotientProjection R S).app A)) := by
      exact congrArg (fun u => u ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).map
          ((quotientProjection R S).app A)) (degreeZeroMap_comp_proved R f g A)
    _ = degreeZeroMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          (degreeZeroMap R f A ≫
            (TopCat.Sheaf.pushforward (ModuleCat R) f).map
              ((quotientProjection R S).app A)) := by
      rw [Functor.map_comp, Category.assoc]
    _ = degreeZeroMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((quotientProjection R T).app
            ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫ quotientMap R f A) := by
      rw [quotientMap_projection]
    _ = ((quotientProjection R U).app
          ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj
            ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)) ≫
        quotientMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (quotientMap R f A) := by
      rw [Functor.map_comp, ← Category.assoc, quotientMap_projection]
    _ = _ := Category.assoc _ _ _

/- END INTEGRATED HELPERS: actual quotient coherence -/

/-- Iterate the specified quotient comparison, using the native Qⁿ. -/
def quotientIterMap {S T : TopCat} (f : S ⟶ T) (A : SheafCategory R S) :
    (n : ℕ) → (quotientIterFunctor R T n).obj
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
        ((quotientIterFunctor R S n).obj A)
  | 0 => 𝟙 _
  | n + 1 => (quotientFunctor R T).map (quotientIterMap f A n) ≫
      quotientMap R f ((quotientIterFunctor R S n).obj A)

/- BEGIN INTEGRATED HELPERS: actual iterated quotient coherence -/
@[reassoc]
theorem quotientIterMap_naturality_proved {S T : TopCat} (f : S ⟶ T)
    {A B : SheafCategory R S} (u : A ⟶ B) (n : ℕ) :
    (quotientIterFunctor R T n).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
        quotientIterMap R f B n =
      quotientIterMap R f A n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          ((quotientIterFunctor R S n).map u) := by
  induction n with
  | zero =>
      simp only [quotientIterFunctor, quotientIterMap, Functor.id_map,
        Category.id_comp, Category.comp_id]
  | succ n ih =>
      simp only [quotientIterFunctor, quotientIterMap, Functor.comp_map, Category.assoc]
      rw [← Category.assoc, ← Functor.map_comp, ih, Functor.map_comp,
        Category.assoc, quotientMap_naturality_proved]

@[simp]
theorem quotientIterMap_id_proved (S : TopCat) (A : SheafCategory R S) (n : ℕ) :
    quotientIterMap R (𝟙 S) A n = 𝟙 ((quotientIterFunctor R S n).obj A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [quotientIterMap, ih, quotientMap_id_proved]
      change (quotientFunctor R S).map (𝟙 ((quotientIterFunctor R S n).obj A)) ≫
        𝟙 _ = 𝟙 _
      exact (Category.comp_id _).trans
        ((quotientFunctor R S).map_id ((quotientIterFunctor R S n).obj A))

theorem quotientIterMap_comp_proved {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (A : SheafCategory R S) (n : ℕ) :
    quotientIterMap R (f ≫ g) A n =
      quotientIterMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (quotientIterMap R f A n) := by
  induction n with
  | zero =>
      change 𝟙 ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)) =
        𝟙 _ ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          (𝟙 ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A))
      exact ((Category.id_comp _).trans
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).map_id
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A))).symm
  | succ n ih =>
      simp only [quotientIterMap, ih, Functor.map_comp, quotientMap_comp_proved,
        Category.assoc]
      rw [quotientMap_naturality_proved_assoc]

/- END INTEGRATED HELPERS: actual iterated quotient coherence -/

/-- The fixed degree-n component D⁰_T(χₙ) followed by the degree-zero
comparison at Qⁿ_S A. -/
def degreeMap {S T : TopCat} (f : S ⟶ T) (A : SheafCategory R S) (n : ℕ) :
    (degreeFunctor R T n).obj
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ⟶
    (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
      ((degreeFunctor R S n).obj A) :=
  (degreeZeroFunctor R T).map (quotientIterMap R f A n) ≫
    degreeZeroMap R f ((quotientIterFunctor R S n).obj A)

@[simp]
theorem degreeMap_zero {S T : TopCat} (f : S ⟶ T) (A : SheafCategory R S) :
    degreeMap R f A 0 = degreeZeroMap R f A := by
  change (degreeZeroFunctor R T).map
    (𝟙 ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)) ≫
      degreeZeroMap R f A = degreeZeroMap R f A
  exact (congrArg (fun u => u ≫ degreeZeroMap R f A)
    ((degreeZeroFunctor R T).map_id
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A))).trans
        (Category.id_comp _)

/- BEGIN INTEGRATED HELPERS: actual degree comparison and chain relation -/
@[reassoc]
theorem degreeMap_naturality_proved {S T : TopCat} (f : S ⟶ T)
    {A B : SheafCategory R S} (u : A ⟶ B) (n : ℕ) :
    (degreeFunctor R T n).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
        degreeMap R f B n =
      degreeMap R f A n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map ((degreeFunctor R S n).map u) := by
  change (degreeZeroFunctor R T).map
      ((quotientIterFunctor R T n).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u)) ≫
      ((degreeZeroFunctor R T).map (quotientIterMap R f B n) ≫
        degreeZeroMap R f ((quotientIterFunctor R S n).obj B)) =
    ((degreeZeroFunctor R T).map (quotientIterMap R f A n) ≫
      degreeZeroMap R f ((quotientIterFunctor R S n).obj A)) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map
        ((degreeZeroFunctor R S).map ((quotientIterFunctor R S n).map u))
  rw [← Category.assoc, ← Functor.map_comp,
    quotientIterMap_naturality_proved, Functor.map_comp,
    Category.assoc, degreeZeroMap_naturality_proved, Category.assoc]

@[simp]
theorem degreeMap_id_proved (S : TopCat) (A : SheafCategory R S) (n : ℕ) :
    degreeMap R (𝟙 S) A n = 𝟙 ((degreeFunctor R S n).obj A) := by
  simp only [degreeMap, quotientIterMap_id_proved, degreeZeroMap_id_proved]
  change (degreeZeroFunctor R S).map (𝟙 ((quotientIterFunctor R S n).obj A)) ≫
    𝟙 _ = 𝟙 _
  exact (Category.comp_id _).trans
    ((degreeZeroFunctor R S).map_id ((quotientIterFunctor R S n).obj A))

theorem degreeMap_comp_proved {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (A : SheafCategory R S) (n : ℕ) :
    degreeMap R (f ≫ g) A n =
      degreeMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (degreeMap R f A n) := by
  simp only [degreeMap, quotientIterMap_comp_proved, Functor.map_comp,
    degreeZeroMap_comp_proved, Category.assoc]
  rw [degreeZeroMap_naturality_proved_assoc]

/-- The actual cokernel projections and augmentations give the chain
equation in every degree of the recursively fixed Godement comparison. -/
theorem degreeMap_comm_proved {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) (i j : ℕ) :
    degreeMap R f A i ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((resolutionFunctor R S).obj A).d i j) =
      ((resolutionFunctor R T).obj
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)).d i j ≫
          degreeMap R f A j := by
  by_cases hij : j = i + 1
  · subst j
    rw [resolutionFunctor_d, resolutionFunctor_d]
    simp only [differential, degreeMap, Functor.map_comp, Category.assoc]
    rw [← quotientMap_projection_assoc,
      (quotientProjection R T).naturality_assoc,
      ← (augmentation R T).naturality_assoc,
      degreeZeroMap_augmentation_proved]
    simp only [quotientIterMap, Category.assoc] <;> rfl
  · have hrel : ¬ (ComplexShape.up ℕ).Rel i j := by
      simpa only [ComplexShape.up_Rel] using Ne.symm hij
    rw [HomologicalComplex.shape _ _ _ hrel, HomologicalComplex.shape _ _ _ hrel,
      Functor.map_zero, comp_zero, zero_comp]

/- END INTEGRATED HELPERS: actual degree comparison and chain relation -/

/-- The chain relation for the prescribed recursively constructed
components and the existing Godement differentials. -/
theorem degreeMap_comm {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) (i j : ℕ) :
    degreeMap R f A i ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((resolutionFunctor R S).obj A).d i j) =
      ((resolutionFunctor R T).obj
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)).d i j ≫
          degreeMap R f A j := by
  exact degreeMap_comm_proved R f A i j

/-- The comparison of the actual natural-degree Godement resolutions.
Every component is fixed by degreeMap above. -/
def resolutionMap {S T : TopCat} (f : S ⟶ T) (A : SheafCategory R S) :
    (resolutionFunctor R T).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).obj
        ((resolutionFunctor R S).obj A) where
  f n := degreeMap R f A n
  comm' i j _ := degreeMap_comm R f A i j

@[simp]
theorem resolutionMap_f {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) (n : ℕ) :
    (resolutionMap R f A).f n = degreeMap R f A n := rfl

@[simp]
theorem resolutionMap_f_zero {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    (resolutionMap R f A).f 0 = degreeZeroMap R f A :=
  degreeMap_zero R f A

/- BEGIN INTEGRATED HELPERS: actual resolution-map coherence -/
@[reassoc]
theorem resolutionMap_naturality_proved {S T : TopCat} (f : S ⟶ T)
    {A B : SheafCategory R S} (u : A ⟶ B) :
    (resolutionFunctor R T).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
        resolutionMap R f B =
      resolutionMap R f A ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).map
          ((resolutionFunctor R S).map u) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact degreeMap_naturality_proved R f u n

theorem resolutionMap_id_proved (S : TopCat) (A : SheafCategory R S) :
    resolutionMap R (𝟙 S) A = 𝟙 ((resolutionFunctor R S).obj A) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact degreeMap_id_proved R S A n

theorem resolutionMap_comp_proved {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (A : SheafCategory R S) :
    resolutionMap R (f ≫ g) A =
      resolutionMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (.up ℕ)).map
          (resolutionMap R f A) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact degreeMap_comp_proved R f g A n

/- END INTEGRATED HELPERS: actual resolution-map coherence -/

/-- Naturality is a conclusion about the prescribed comparison. -/
@[reassoc]
theorem resolutionMap_naturality {S T : TopCat} (f : S ⟶ T)
    {A B : SheafCategory R S} (u : A ⟶ B) :
    (resolutionFunctor R T).map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
        resolutionMap R f B =
      resolutionMap R f A ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).map
          ((resolutionFunctor R S).map u) := by
  exact resolutionMap_naturality_proved R f u

def resolutionComparison {S T : TopCat} (f : S ⟶ T) :
    TopCat.Sheaf.pushforward (ModuleCat R) f ⋙ resolutionFunctor R T ⟶
      resolutionFunctor R S ⋙
        (TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ) where
  app A := resolutionMap R f A
  naturality A B u := resolutionMap_naturality R f u

/-- The direct image of the actual augmentation, with its degree-zero
source presented by the same native single-complex functor. -/
def directImageResolutionAugmentation {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    (CochainComplex.single₀ (SheafCategory R T)).obj
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ⟶
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).obj
      ((resolutionFunctor R S).obj A) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  refine (CochainComplex.fromSingle₀Equiv _ (P.obj A)).symm ?_
  refine ⟨P.map ((augmentation R S).app A), ?_⟩
  change P.map ((augmentation R S).app A) ≫
    P.map (((resolutionFunctor R S).obj A).d 0 1) = 0
  rw [← Functor.map_comp, resolutionFunctor_d]
  change P.map ((augmentation R S).app A ≫
    ((quotientProjection R S).app A ≫
      (augmentation R S).app ((quotientFunctor R S).obj A))) = 0
  have hz : (augmentation R S).app A ≫ (quotientProjection R S).app A = 0 :=
    NatTrans.congr_app (cokernel.condition (augmentation R S)) A
  rw [← Category.assoc, hz, zero_comp, Functor.map_zero]

@[simp]
theorem directImageResolutionAugmentation_f_zero {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    (directImageResolutionAugmentation R f A).f 0 =
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map ((augmentation R S).app A) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

@[reassoc]
theorem resolutionMap_augmentation {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    resolutionAugmentation R T ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
      resolutionMap R f A = directImageResolutionAugmentation R f A := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      simp only [comp_f, resolutionAugmentation_f_zero, resolutionMap_f_zero,
        directImageResolutionAugmentation_f_zero]
      exact degreeZeroMap_augmentation R f A
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) (n + 1)
          (by omega)).eq_of_src _ _

/-- Strict identity normalization of the actual Godement comparison.
Sheaf pushforward along the identity is definitionally the identity. -/
@[simp]
theorem resolutionMap_id (S : TopCat) (A : SheafCategory R S) :
    resolutionMap R (𝟙 S) A = 𝟙 ((resolutionFunctor R S).obj A) := by
  exact resolutionMap_id_proved R S A

/-- Strict composition for the actual Godement comparison. The two
iterated degreewise pushforwards agree definitionally in this model. -/
theorem resolutionMap_comp {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (A : SheafCategory R S) :
    resolutionMap R (f ≫ g) A =
      resolutionMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (.up ℕ)).map
          (resolutionMap R f A) := by
  exact resolutionMap_comp_proved R f g A

end CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison
