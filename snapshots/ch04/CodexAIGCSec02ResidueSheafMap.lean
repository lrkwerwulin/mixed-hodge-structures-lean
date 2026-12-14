import CodexAIGCSec02PointwiseResidueRestriction
import CodexAIGCLogFormGluing
import Mathlib.Algebra.Ring.NegOnePow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.Sec02ResidueSheafMap

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold}
  (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

abbrev E := (intersectionBoundary D I).divisor

abbrev SectionFamily :=
  ∀ (q : ℕ) (V : Opens X.space),
    LogarithmicForm D V (I.card + q) →ₗ[ℂ] LogarithmicForm (E D I) (stratumOpen D I V) q

def RestrictionLaw (R : SectionFamily D I) : Prop :=
  ∀ (q : ℕ) {V W : Opens X.space} (h : W ≤ V),
    (logFormRestrict (E D I) (Sec02PointwiseResidueRestriction.stratumRestriction D I h) q).comp
        (R q V) = (R q W).comp (logFormRestrict D h (I.card + q))

def DifferentialLaw (R : SectionFamily D I) : Prop :=
  ∀ (q : ℕ) (V : Opens X.space) (a : LogarithmicForm D V (I.card + q)),
    R (q + 1) V (logFormDerivative D V (I.card + q) a) =
      (-1 : ℂ)^I.card • logFormDerivative (E D I) (stratumOpen D I V) q (R q V a)

def sectionUnit {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y) (p : ℕ) :
    logFormPresheaf F p ⟶ (logarithmicFormSheaf F p).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).unit.app _

private theorem unit_isIso {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y) (p : ℕ) :
    IsIso (sectionUnit F p) :=
  isIso_toSheafify (Opens.grothendieckTopology Y.space) (LogFormGluing.isSheaf Y F p)

def presheafMap (R : SectionFamily D I) (hR : RestrictionLaw D I R) (q : ℕ) :
    logFormPresheaf D (I.card + q) ⟶
      (TopCat.Presheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).obj
        (logFormPresheaf (E D I) q) where
  app V := ModuleCat.ofHom (R q V.unop)
  naturality V W f := by
    apply ModuleCat.hom_ext
    exact (hR q (leOfHom f.unop)).symm

def sheafMap (R : SectionFamily D I) (hR : RestrictionLaw D I R) (q : ℕ) :
    logarithmicFormSheaf D (I.card + q) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).obj
        (logarithmicFormSheaf (E D I) q) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).homEquiv _ _).symm
    (presheafMap D I R hR q ≫
      (TopCat.Presheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).map
        (sectionUnit (E D I) q))

theorem sheafMap_apply (R : SectionFamily D I) (hR : RestrictionLaw D I R)
    (q : ℕ) (V : Opens X.space) (a : LogarithmicForm D V (I.card + q)) :
    ((sheafMap D I R hR q).hom.app (op V)).hom
        (((sectionUnit D (I.card + q)).app (op V)).hom a) =
      ((sectionUnit (E D I) q).app (op (stratumOpen D I V))).hom (R q V a) := by
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let F := TopCat.Presheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map
  have h : sectionUnit D (I.card + q) ≫ (sheafMap D I R hR q).hom =
      presheafMap D I R hR q ≫ F.map (sectionUnit (E D I) q) :=
    (adj.homEquiv _ _).apply_symm_apply _
  exact congrArg (fun u => (u.app (op V)).hom a) h

theorem ext_on_sections {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y) (p : ℕ)
    {A : ModuleSheaf ℂ Y.space} {f g : logarithmicFormSheaf F p ⟶ A}
    (h : ∀ (V : Opens Y.space) (a : LogarithmicForm F V p),
      (f.hom.app (op V)).hom (((sectionUnit F p).app (op V)).hom a) =
      (g.hom.app (op V)).hom (((sectionUnit F p).app (op V)).hom a)) : f = g := by
  apply (sheafToPresheaf (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).map_injective
  change f.hom = g.hom
  apply NatTrans.ext
  funext V
  haveI : IsIso (sectionUnit F p) := unit_isIso F p
  haveI : IsIso ((sectionUnit F p).app V) :=
    NatIso.isIso_app_of_isIso (sectionUnit F p) V
  apply (cancel_epi ((sectionUnit F p).app V)).1
  apply ModuleCat.hom_ext
  exact LinearMap.ext (h V.unop)

private def sectionDifferential {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y) (p : ℕ) :
    logFormPresheaf F p ⟶ logFormPresheaf F (p + 1) where
  app V := ModuleCat.ofHom (logFormDerivative F V.unop p)
  naturality V W f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_restrict Y (Set.inter_subset_inter_left _ (leOfHom f.unop)) p) a.val

theorem differential_apply {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y) (p : ℕ)
    (V : Opens Y.space) (a : LogarithmicForm F V p) :
    ((logDifferential F p).hom.app (op V)).hom (((sectionUnit F p).app (op V)).hom a) =
      ((sectionUnit F (p + 1)).app (op V)).hom (logFormDerivative F V p a) := by
  have h : sectionUnit F p ≫ (logDifferential F p).hom =
      sectionDifferential F p ≫ sectionUnit F (p + 1) :=
    ((sheafificationAdjunction (Opens.grothendieckTopology Y.space)
      (ModuleCat ℂ)).unit.naturality (sectionDifferential F p)).symm
  exact congrArg (fun u => (u.app (op V)).hom a) h

set_option maxHeartbeats 550000 in
theorem differential (R : SectionFamily D I) (hr : RestrictionLaw D I R)
    (hd : DifferentialLaw D I R) (q : ℕ) :
    logDifferential D (I.card + q) ≫ sheafMap D I R hr (q + 1) =
      (-(I.card : ℤ)).negOnePow • (sheafMap D I R hr q ≫
        (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).map
          (logDifferential (E D I) q)) := by
  apply ext_on_sections D (I.card + q)
  intro V a
  let U := stratumOpen D I V
  let u := ((sectionUnit D (I.card + q)).app (op V)).hom a
  let b := logFormDerivative D V (I.card + q) a
  let v := R q V a
  let e := (sectionUnit (E D I) (q + 1)).app (op U)
  let T := (logDifferential (E D I) q).hom.app (op U)
  let s : ℤ := (-(I.card : ℤ)).negOnePow
  change ((sheafMap D I R hr (q + 1)).hom.app (op V)).hom
      (((logDifferential D (I.card + q)).hom.app (op V)).hom u) =
    s • T.hom (((sheafMap D I R hr q).hom.app (op V)).hom u)
  have hs : (s : ℂ) = (-1 : ℂ)^I.card := by
    dsimp only [s]
    rw [Int.negOnePow_neg]
    exact Int.cast_negOnePow_natCast ℂ I.card
  calc
    _ = e.hom (R (q + 1) V b) := by
      dsimp only [u]
      rw [differential_apply D (I.card + q) V a]
      exact sheafMap_apply D I R hr (q + 1) V b
    _ = s • e.hom (logFormDerivative (E D I) U q v) := by
      have h := hd q V a
      change R (q + 1) V b = (-1 : ℂ)^I.card • logFormDerivative (E D I) U q v at h
      rw [h, map_smul, ← Int.cast_smul_eq_zsmul ℂ, hs]
    _ = _ := by
      have h₁ : ((sheafMap D I R hr q).hom.app (op V)).hom u =
          ((sectionUnit (E D I) q).app (op U)).hom v := sheafMap_apply D I R hr q V a
      have h₂ : T.hom (((sectionUnit (E D I) q).app (op U)).hom v) =
          e.hom (logFormDerivative (E D I) U q v) := differential_apply (E D I) q U v
      rw [h₁, h₂]

private theorem unit_transport {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y)
    {j k : ℕ} (h : j = k) (V : Opens Y.space) (v : LogarithmicForm F V j) :
    ((eqToHom (congrArg (logarithmicFormSheaf F) h)).hom.app (op V)).hom
      (((sectionUnit F j).app (op V)).hom v) =
    ((sectionUnit F k).app (op V)).hom (cast (congrArg (LogarithmicForm F V) h) v) := by
  cases h
  rfl

theorem boundary (R : SectionFamily D I) (hr : RestrictionLaw D I R)
    {p : ℕ} (hp : p + 1 = I.card)
    (hz : ∀ (V : Opens X.space) (a : LogarithmicForm D V p),
      R 0 V (cast (congrArg (LogarithmicForm D V) hp) (logFormDerivative D V p a)) = 0) :
    logDifferential D p ≫
      eqToHom (congrArg (logarithmicFormSheaf D) hp) ≫ sheafMap D I R hr 0 = 0 := by
  apply ext_on_sections D p
  intro V a
  let u := ((sectionUnit D p).app (op V)).hom a
  change ((sheafMap D I R hr 0).hom.app (op V)).hom
      (((eqToHom (congrArg (logarithmicFormSheaf D) hp)).hom.app (op V)).hom
        (((logDifferential D p).hom.app (op V)).hom u)) = 0
  dsimp only [u]
  rw [differential_apply D p V a, unit_transport D hp V]
  refine (sheafMap_apply D I R hr 0 V
    (cast (congrArg (LogarithmicForm D V) hp) (logFormDerivative D V p a))).trans ?_
  rw [hz V a]
  exact map_zero _

#print axioms sheafMap_apply
#print axioms differential
#print axioms boundary

end CodexAIGC.Sec02ResidueSheafMap

