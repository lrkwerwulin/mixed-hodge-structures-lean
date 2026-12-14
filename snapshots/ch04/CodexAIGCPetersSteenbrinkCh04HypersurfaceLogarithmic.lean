import CodexAIGCLocalReducedEquationDivision
import CodexAIGCReducedCoordinateEquation
import CodexAIGCRestrictedAnalyticChart
import CodexAIGCCoordinateProductIdeal
import CodexAIGCPetersSteenbrinkCh04HolomorphicFunctions

/-!
The opening definition on pp.89--90 allows a singular, reducible hypersurface
inside a smooth complex manifold.  Normal crossings are imposed only for the
subsequent comparison theorem.  This module supplies that broader definition;
it makes no logarithmic de Rham comparison claim for arbitrary hypersurfaces.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

/-- A reduced effective local equation in the actual holomorphic function ring.
The principal ideal remains radical under restriction; the equation is a
nonzerodivisor.  These are geometric conditions, with no cohomology conclusion. -/
structure ReducedHypersurfaceEquation (X : AnalyticManifold)
    (S : Set X.space) (V : Opens X.space) where
  function : HolomorphicFunction X V
  zero_locus : ∀ x : V, function.val x = 0 ↔ x.val ∈ S
  reduced : ∀ (W : Opens X.space) (h : W ≤ V),
    (Ideal.span ({functionRestrict X h function} : Set (HolomorphicFunction X W))).IsRadical
  regular : ∀ (W : Opens X.space) (h : W ≤ V) (g : HolomorphicFunction X W),
    functionRestrict X h function * g = 0 → g = 0

structure AnalyticHypersurface (X : AnalyticManifold) where
  support : Set X.space
  closed : IsClosed support
  locally_principal : ∀ x : X.space, ∃ V : Opens X.space,
    x ∈ V ∧ Nonempty (ReducedHypersurfaceEquation X support V)

def AnalyticHypersurface.openComplement {X : AnalyticManifold}
    (D : AnalyticHypersurface X) : Opens X.space :=
  ⟨D.supportᶜ, D.closed.isOpen_compl⟩

def AnalyticHypersurface.inclusion {X : AnalyticManifold}
    (D : AnalyticHypersurface X) : TopCat.of D.openComplement ⟶ X.space :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Multiplication by a reduced equation extends holomorphically across D. -/
def hypersurfaceHasSimplePole {X : AnalyticManifold} (D : AnalyticHypersurface X)
    (V : Opens X.space) (p : ℕ)
    (a : HolomorphicForm X (V ⊓ D.openComplement) p) : Prop :=
  ∀ x : V, ∃ O : Opens X.space, ∃ h : O ≤ V,
    x.val ∈ O ∧ ∃ t : ReducedHypersurfaceEquation X D.support O,
      ∃ b : HolomorphicForm X O p,
        coefficientFormMultiply X (O ⊓ D.openComplement) p
          (functionRestrict X inf_le_left t.function)
          (formRestrict X (by intro y hy; exact ⟨h hy.1, hy.2⟩) p a) =
        formRestrict X (by intro y hy; exact hy.1) p b

private theorem simplePoleExtension_iff {X : AnalyticManifold}
    (C : Opens X.space) {V O : Opens X.space} (h : O ≤ V) (p : ℕ)
    (a : HolomorphicForm X (V ⊓ C) p)
    (t : HolomorphicFunction X O) (b : HolomorphicForm X O p) :
    (coefficientFormMultiply X (O ⊓ C) p
      (functionRestrict X inf_le_left t) (formRestrict X (inf_le_inf_right _ h) p a) =
        formRestrict X inf_le_left p b) ↔
      ∀ (e : Chart X) (y : O) (_ : y.val ∈ C), y.val ∈ e.val.source →
        b.val e (e.val y.val) = t.val y • a.val e (e.val y.val) := by
  classical
  let W := O ⊓ C
  let hWA : (W : Set X.space) ⊆ V ⊓ C := inf_le_inf_right _ h
  let hWB : (W : Set X.space) ⊆ O := inf_le_left
  have hat (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X W e) :
      (coefficientFormMultiply X W p (functionRestrict X inf_le_left t)
        (formRestrict X hWA p a)).val e z =
        t.val ⟨e.val.symm z, (interior_subset hz.2).1⟩ • a.val e z := by
    change (if _hz : z ∈ chartDomain X W e then
      (functionRestrict X inf_le_left t).val ⟨e.val.symm z, interior_subset _hz.2⟩ •
        (if z ∈ chartDomain X W e then a.val e z else 0) else 0) = _
    rw [dif_pos hz, if_pos hz]
    rfl
  have hb (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X W e) :
      (formRestrict X hWB p b).val e z = b.val e z := if_pos hz
  change (coefficientFormMultiply X W p (functionRestrict X inf_le_left t)
    (formRestrict X hWA p a) = formRestrict X hWB p b) ↔ _
  constructor
  · intro H e y hy he
    let yw : W := ⟨y.val, y.property, hy⟩
    have hz := HolomorphicCoordinateFunctions.coordinate_mem e W yw he
    have Eq := congrArg (fun s : HolomorphicForm X W p => s.val e (e.val y.val)) H
    rw [hat e _ hz, hb e _ hz] at Eq
    have hy' : (⟨e.val.symm (e.val y.val), (interior_subset hz.2).1⟩ : O) = y :=
      Subtype.ext (e.val.left_inv he)
    rw [hy'] at Eq
    exact Eq.symm
  · intro H
    apply Subtype.ext
    funext e z
    by_cases hz : z ∈ chartDomain X W e
    · rw [hat e z hz, hb e z hz]
      let y : O := ⟨e.val.symm z, (interior_subset hz.2).1⟩
      have Eq := H e y (interior_subset hz.2).2 (e.val.map_target hz.1)
      change b.val e (e.val (e.val.symm z)) = t.val y • a.val e (e.val (e.val.symm z)) at Eq
      rw [e.val.right_inv hz.1] at Eq
      exact Eq.symm
    · rw [(coefficientFormMultiply X W p (functionRestrict X inf_le_left t)
        (formRestrict X hWA p a)).property.1.1 e z hz, (formRestrict X hWB p b).property.1.1 e z hz]

private def restrictReducedEquation {X : AnalyticManifold} {S : Set X.space}
    {V W : Opens X.space} (h : W ≤ V) (t : ReducedHypersurfaceEquation X S V) :
    ReducedHypersurfaceEquation X S W where
  function := functionRestrict X h t.function
  zero_locus y := t.zero_locus ⟨y.val, h y.property⟩
  reduced U hU := t.reduced U (hU.trans h)
  regular U hU := t.regular U (hU.trans h)

private theorem formRestrict_on_chart {X : AnalyticManifold} {V W : Opens X.space}
    (h : W ≤ V) {p : ℕ} (a : HolomorphicForm X V p)
    (e : Chart X) (x : W) (hx : x.val ∈ e.val.source) :
    (formRestrict X h p a).val e (e.val x.val) = a.val e (e.val x.val) := by
  have hz := HolomorphicCoordinateFunctions.coordinate_mem e W x hx
  exact if_pos hz

private theorem coefficientFormMultiply_on_chart {X : AnalyticManifold} {W : Opens X.space}
    {p : ℕ} (f : HolomorphicFunction X W) (a : HolomorphicForm X W p)
    (e : Chart X) (x : W) (hx : x.val ∈ e.val.source) :
    (coefficientFormMultiply X W p f a).val e (e.val x.val) = f.val x • a.val e (e.val x.val) := by
  have hz := HolomorphicCoordinateFunctions.coordinate_mem e W x hx
  change (if hy : e.val x.val ∈ chartDomain X W e then
    f.val ⟨e.val.symm (e.val x.val), interior_subset hy.2⟩ • a.val e (e.val x.val) else 0) = _
  rw [dif_pos hz]
  have he : (⟨e.val.symm (e.val x.val), interior_subset hz.2⟩ : W) = x :=
    Subtype.ext (e.val.left_inv hx)
  rw [he]

private theorem hypersurfaceHasSimplePole_zero {X : AnalyticManifold}
    (D : AnalyticHypersurface X) (V : Opens X.space) (p : ℕ) :
    hypersurfaceHasSimplePole D V p 0 := by
  intro x
  obtain ⟨O, hx, ⟨t⟩⟩ := D.locally_principal x.val
  let U := O ⊓ V
  let tU := restrictReducedEquation (show U ≤ O from inf_le_left) t
  refine ⟨U, inf_le_right, ⟨hx, x.property⟩, tU, 0, ?_⟩
  apply (simplePoleExtension_iff D.openComplement inf_le_right p 0 tU.function 0).mpr
  intro e y hy he
  change (0 : Alt X p) = tU.function.val y • (0 : Alt X p)
  apply ContinuousAlternatingMap.ext
  intro v
  change (0 : ℂ) = tU.function.val y * 0
  rw [mul_zero]

private theorem hypersurfaceHasSimplePole_smul {X : AnalyticManifold}
    (D : AnalyticHypersurface X) (V : Opens X.space) (p : ℕ) (c : ℂ)
    (a : HolomorphicForm X (V ⊓ D.openComplement) p)
    (ha : hypersurfaceHasSimplePole D V p a) : hypersurfaceHasSimplePole D V p (c • a) := by
  intro x
  obtain ⟨O, hO, hx, t, b, hb⟩ := ha x
  refine ⟨O, hO, hx, t, c • b, ?_⟩
  apply (simplePoleExtension_iff D.openComplement hO p (c • a) t.function (c • b)).mpr
  intro e y hy he
  have heq := (simplePoleExtension_iff D.openComplement hO p a t.function b).mp hb e y hy he
  change c • b.val e (e.val y.val) = t.function.val y • (c • a.val e (e.val y.val))
  rw [heq, smul_comm]

private theorem hypersurfaceHasSimplePole_add {X : AnalyticManifold}
    (D : AnalyticHypersurface X) (V : Opens X.space) (p : ℕ)
    (a b : HolomorphicForm X (V ⊓ D.openComplement) p)
    (ha : hypersurfaceHasSimplePole D V p a) (hb : hypersurfaceHasSimplePole D V p b) :
    hypersurfaceHasSimplePole D V p (a + b) := by
  intro x
  obtain ⟨Oa, hOa, hxa, ta, A, hA⟩ := ha x
  obtain ⟨Ob, hOb, hxb, tb, B, hB⟩ := hb x
  let e := selectedAtlasChart X x.val
  have hxe : x.val ∈ e.val.source := (Classical.choose_spec (X.covers x.val)).2
  let U := (Oa ⊓ Ob) ⊓ (⟨e.val.source, e.val.open_source⟩ : Opens X.space)
  let hUa : U ≤ Oa := inf_le_left.trans inf_le_left
  let hUb : U ≤ Ob := inf_le_left.trans inf_le_right
  let taU := restrictReducedEquation hUa ta
  let tbU := restrictReducedEquation hUb tb
  have he : (U : Set X.space) ⊆ e.val.source := fun _ hy => hy.2
  obtain ⟨W, hW, hxW, ⟨q, hq⟩⟩ := ReducedEquationDivision.local_dvd e U he tbU.function taU.function
    (fun y ht => (taU.zero_locus y).mpr ((tbU.zero_locus y).mp ht))
    tbU.reduced tbU.regular ⟨x.val, ⟨hxa, hxb⟩, hxe⟩
  let hWa := hW.trans hUa
  let hWb := hW.trans hUb
  let hWV := hWa.trans hOa
  let tW := restrictReducedEquation hWa ta
  let AW := formRestrict X hWa p A
  let BW := formRestrict X hWb p B
  let C := AW + coefficientFormMultiply X W p q BW
  refine ⟨W, hWV, hxW, tW, C, ?_⟩
  apply (simplePoleExtension_iff D.openComplement hWV p (a + b) tW.function C).mpr
  intro d y hy hd
  let ya : Oa := ⟨y.val, hWa y.property⟩
  let yb : Ob := ⟨y.val, hWb y.property⟩
  have hA' := (simplePoleExtension_iff D.openComplement hOa p a ta.function A).mp hA d ya hy hd
  have hB' := (simplePoleExtension_iff D.openComplement hOb p b tb.function B).mp hB d yb hy hd
  have hq' := congrArg (fun f : HolomorphicFunction X W => f.val y) hq
  change ta.function.val ya = tb.function.val yb * q.val y at hq'
  change AW.val d (d.val y.val) + (coefficientFormMultiply X W p q BW).val d (d.val y.val) =
    ta.function.val ya • (a.val d (d.val y.val) + b.val d (d.val y.val))
  rw [coefficientFormMultiply_on_chart q BW d y hd, formRestrict_on_chart hWa A d y hd,
    formRestrict_on_chart hWb B d y hd, hA', hB', smul_add, smul_smul, mul_comm (q.val y), ← hq']

set_option maxHeartbeats 800000 in
private theorem hypersurfaceHasSimplePole_restrict {X : AnalyticManifold}
    (D : AnalyticHypersurface X) {V W : Opens X.space} (h : W ≤ V) (p : ℕ)
    (a : HolomorphicForm X (V ⊓ D.openComplement) p) (ha : hypersurfaceHasSimplePole D V p a) :
    hypersurfaceHasSimplePole D W p (formRestrict X (inf_le_inf_right _ h) p a) := by
  intro x
  obtain ⟨O, hO, hx, t, b, hb⟩ := ha ⟨x.val, h x.property⟩
  let U := O ⊓ W
  let hUO : U ≤ O := inf_le_left
  let hUW : U ≤ W := inf_le_right
  let tU := restrictReducedEquation hUO t
  let bU := formRestrict X hUO p b
  let aW := formRestrict X (inf_le_inf_right _ h) p a
  refine ⟨U, hUW, ⟨hx, x.property⟩, tU, bU, ?_⟩
  apply (simplePoleExtension_iff D.openComplement hUW p aW tU.function bU).mpr
  intro e y hy he
  let yo : O := ⟨y.val, hUO y.property⟩
  let Wc : Opens X.space := W ⊓ D.openComplement
  let yw : Wc := ⟨y.val, hUW y.property, hy⟩
  have h' := (simplePoleExtension_iff D.openComplement hO p a t.function b).mp hb e yo hy he
  let hC : Wc ≤ V ⊓ D.openComplement := inf_le_inf_right D.openComplement h
  have hbr := formRestrict_on_chart hUO b e y he
  have har := formRestrict_on_chart hC a e yw he
  change (formRestrict X hUO p b).val e (e.val y.val) = t.function.val yo •
    (formRestrict X hC p a).val e (e.val yw.val)
  exact hbr.trans (h'.trans (congrArg (t.function.val yo • ·) har.symm))

def hypersurfaceLogarithmicForms {X : AnalyticManifold} (D : AnalyticHypersurface X)
    (V : Opens X.space) (p : ℕ) :
    Submodule ℂ (HolomorphicForm X (V ⊓ D.openComplement) p) where
  carrier := {a | hypersurfaceHasSimplePole D V p a ∧
    hypersurfaceHasSimplePole D V (p+1) (formDerivative X (V ⊓ D.openComplement) p a)}
  zero_mem' := by
    refine ⟨hypersurfaceHasSimplePole_zero D V p, ?_⟩
    rw [map_zero]
    exact hypersurfaceHasSimplePole_zero D V (p+1)
  add_mem' := by
    intro a b ha hb
    change hypersurfaceHasSimplePole D V p (a + b) ∧
      hypersurfaceHasSimplePole D V (p+1) (formDerivative X (V ⊓ D.openComplement) p (a + b))
    refine ⟨hypersurfaceHasSimplePole_add D V p a b ha.1 hb.1, ?_⟩
    rw [map_add]
    exact hypersurfaceHasSimplePole_add D V (p+1) _ _ ha.2 hb.2
  smul_mem' := by
    intro c a ha
    change hypersurfaceHasSimplePole D V p (c • a) ∧
      hypersurfaceHasSimplePole D V (p+1) (formDerivative X (V ⊓ D.openComplement) p (c • a))
    refine ⟨hypersurfaceHasSimplePole_smul D V p c a ha.1, ?_⟩
    rw [map_smul]
    exact hypersurfaceHasSimplePole_smul D V (p+1) c _ ha.2

abbrev HypersurfaceLogarithmicForm {X : AnalyticManifold} (D : AnalyticHypersurface X)
    (V : Opens X.space) (p : ℕ) := ↥(hypersurfaceLogarithmicForms D V p)

instance hypersurfaceLogFormAddCommGroup {X : AnalyticManifold}
    (D : AnalyticHypersurface X) (V : Opens X.space) (p : ℕ) :
    AddCommGroup (HypersurfaceLogarithmicForm D V p) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The defining condition includes the derivative condition as a separate conjunct. -/
theorem hypersurfaceLogForm_poles {X : AnalyticManifold} (D : AnalyticHypersurface X)
    (V : Opens X.space) (p : ℕ) (a : HypersurfaceLogarithmicForm D V p) :
    hypersurfaceHasSimplePole D V p a.val ∧
    hypersurfaceHasSimplePole D V (p+1)
      (formDerivative X (V ⊓ D.openComplement) p a.val) := a.property

def hypersurfaceLogFormDerivative {X : AnalyticManifold} (D : AnalyticHypersurface X)
    (V : Opens X.space) (p : ℕ) :
    HypersurfaceLogarithmicForm D V p →ₗ[ℂ] HypersurfaceLogarithmicForm D V (p+1) where
  toFun a := ⟨formDerivative X (V ⊓ D.openComplement) p a.val, by
    refine ⟨a.property.2, ?_⟩
    have h := LinearMap.congr_fun (formDerivative_squared X (V ⊓ D.openComplement) p) a.val
    change formDerivative X (V ⊓ D.openComplement) (p+1)
      (formDerivative X (V ⊓ D.openComplement) p a.val) = 0 at h
    rw [h]
    exact hypersurfaceHasSimplePole_zero D V (p+1+1)⟩
  map_add' a b := Subtype.ext (map_add (formDerivative X (V ⊓ D.openComplement) p) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (formDerivative X (V ⊓ D.openComplement) p) r a.val)

def hypersurfaceLogFormRestrict {X : AnalyticManifold} (D : AnalyticHypersurface X)
    {V W : Opens X.space} (h : W ≤ V) (p : ℕ) :
    HypersurfaceLogarithmicForm D V p →ₗ[ℂ] HypersurfaceLogarithmicForm D W p where
  toFun a := ⟨formRestrict X (by intro x hx; exact ⟨h hx.1, hx.2⟩) p a.val, by
    refine ⟨hypersurfaceHasSimplePole_restrict D h p a.val a.property.1, ?_⟩
    have hd := LinearMap.congr_fun (formDerivative_restrict X (inf_le_inf_right _ h) p) a.val
    change formDerivative X (W ⊓ D.openComplement) p
        (formRestrict X (inf_le_inf_right _ h) p a.val) =
      formRestrict X (inf_le_inf_right _ h) (p+1)
        (formDerivative X (V ⊓ D.openComplement) p a.val) at hd
    rw [hd]
    exact hypersurfaceHasSimplePole_restrict D h (p+1) _ a.property.2⟩
  map_add' a b := Subtype.ext (map_add (formRestrict X (inf_le_inf_right _ h) p) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (formRestrict X (inf_le_inf_right _ h) p) r a.val)

def hypersurfaceLogFormPresheaf {X : AnalyticManifold} (D : AnalyticHypersurface X) (p : ℕ) :
    TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj V := ModuleCat.of ℂ (HypersurfaceLogarithmicForm D V.unop p)
  map u := ModuleCat.ofHom (hypersurfaceLogFormRestrict D (leOfHom u.unop) p)
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X (V.unop ⊓ D.openComplement) e then a.val.val e z else 0) =
      a.val.val e z
    by_cases hz : z ∈ chartDomain X (V.unop ⊓ D.openComplement) e
    · exact if_pos hz
    · exact (if_neg hz).trans (a.val.property.1.1 e z hz).symm
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X (W.unop ⊓ D.openComplement) e then a.val.val e z else 0) =
      (if z ∈ chartDomain X (W.unop ⊓ D.openComplement) e then
        (if z ∈ chartDomain X (V.unop ⊓ D.openComplement) e then a.val.val e z else 0) else 0)
    by_cases hz : z ∈ chartDomain X (W.unop ⊓ D.openComplement) e
    · have hv : z ∈ chartDomain X (V.unop ⊓ D.openComplement) e :=
        ⟨hz.1, interior_mono (inf_le_inf_right D.openComplement (leOfHom g.unop)) hz.2⟩
      simp only [if_pos hz, if_pos hv]
    · simp only [if_neg hz]

def hypersurfaceLogFormSheaf {X : AnalyticManifold} (D : AnalyticHypersurface X) (p : ℕ) :
    ModuleSheaf ℂ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).obj
    (hypersurfaceLogFormPresheaf D p)

private def hypersurfaceLogDerivativeNatural {X : AnalyticManifold} (D : AnalyticHypersurface X)
    (p : ℕ) : hypersurfaceLogFormPresheaf D p ⟶ hypersurfaceLogFormPresheaf D (p+1) where
  app V := ModuleCat.ofHom (hypersurfaceLogFormDerivative D V.unop p)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_restrict X (inf_le_inf_right D.openComplement (leOfHom f.unop)) p) a.val

def hypersurfaceLogDifferential {X : AnalyticManifold} (D : AnalyticHypersurface X) (p : ℕ) :
    hypersurfaceLogFormSheaf D p ⟶ hypersurfaceLogFormSheaf D (p+1) :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    (hypersurfaceLogDerivativeNatural D p)

theorem hypersurfaceLogDifferential_squared {X : AnalyticManifold}
    (D : AnalyticHypersurface X) (p : ℕ) :
    hypersurfaceLogDifferential D p ≫ hypersurfaceLogDifferential D (p+1) = 0 := by
  let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
    presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let δ := hypersurfaceLogDerivativeNatural D
  change F.map (δ p) ≫ F.map (δ (p+1)) = 0
  rw [← F.map_comp]
  have h : δ p ≫ δ (p+1) = 0 := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun (formDerivative_squared X (V.unop ⊓ D.openComplement) p) a.val
  rw [h]
  exact F.map_zero _ _

def hypersurfaceLogDeRhamNat {X : AnalyticManifold} (D : AnalyticHypersurface X) :
    CochainComplex (ModuleSheaf ℂ X.space) ℕ :=
  CochainComplex.of (hypersurfaceLogFormSheaf D) (hypersurfaceLogDifferential D)
    (hypersurfaceLogDifferential_squared D)

def hypersurfaceLogDeRham {X : AnalyticManifold} (D : AnalyticHypersurface X) :
    CochainComplex (ModuleSheaf ℂ X.space) ℤ := extendNat (hypersurfaceLogDeRhamNat D)

private def sncBranchCoordinates {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
    {x : X.space} (c : AdaptedChart D x) : Finset (Fin X.dimension) :=
  (Finset.univ : Finset (Fin c.branches)).map (Fin.castLEEmb c.branches_le)

private theorem sncBranchCoordinates_product {X : AnalyticManifold} {N : ℕ}
    {D : Fin N → Set X.space} {x : X.space} (c : AdaptedChart D x) (z : Coordinates X) :
    CodexAIGC.CoordinatePoleIdentity.product (sncBranchCoordinates c) z = localEquation c z := by
  unfold CoordinatePoleIdentity.product sncBranchCoordinates localEquation
  rw [Finset.prod_map]
  rfl

private theorem sncBranchCoordinates_zero {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {x : X.space} (c : AdaptedChart D.component x) {y : X.space} (hy : y ∈ c.chart.val.source) :
    CoordinatePoleIdentity.product (sncBranchCoordinates c) (c.chart.val y) = 0 ↔
      y ∈ D.support := by
  rw [sncBranchCoordinates_product, localEquation, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, _, ha⟩
    exact Set.mem_iUnion.mpr ⟨c.label a,
      (c.component_equation (c.label a) y hy).2 ⟨a, rfl, ha⟩⟩
  · intro hyD
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hyD
    obtain ⟨a, _, ha⟩ := (c.component_equation i y hy).1 hi
    exact ⟨a, Finset.mem_univ _, ha⟩

private def sncEquationOn {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {x : X.space} (c : AdaptedChart D.component x) (U : Opens X.space)
    (hU : (U : Set X.space) ⊆ c.chart.val.source) : ReducedHypersurfaceEquation X D.support U where
  function := CoordinateProductIdeal.equation c.chart U hU (sncBranchCoordinates c)
  zero_locus y := by
    rw [CoordinateProductIdeal.equation_at]
    exact sncBranchCoordinates_zero D c (hU y.property)
  reduced W h := by
    rw [CoordinateProductIdeal.equation_restrict]
    exact CoordinateProductIdeal.radical c.chart W _ _
  regular W h g hg := by
    rw [CoordinateProductIdeal.equation_restrict] at hg
    exact CoordinateProductIdeal.regular c.chart W _ _ g hg

/-- The broader definition specializes to the SNC divisor already in the chapter. -/
theorem snc_reducedHypersurfaceEquations {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    ∃ V : Opens X.space, x ∈ V ∧ Nonempty (ReducedHypersurfaceEquation X D.support V) := by
  obtain ⟨c⟩ := D.adapted x
  exact ⟨⟨c.chart.val.source, c.chart.val.open_source⟩, c.contains,
    ⟨sncEquationOn D c _ (fun _ hy => hy)⟩⟩

def sncAnalyticHypersurface {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    AnalyticHypersurface X where
  support := D.support
  closed := isClosed_iUnion_of_finite D.component_closed
  locally_principal := snc_reducedHypersurfaceEquations D

theorem hypersurfaceSimplePole_agrees_snc {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : HolomorphicForm X (V ⊓ D.openComplement) p) :
    hypersurfaceHasSimplePole (sncAnalyticHypersurface D) V p a ↔
      HasSimplePole D V p a := by
  classical
  constructor
  · intro H x hx
    obtain ⟨O, hOV, hxO, t, b, h⟩ := H ⟨x, hx⟩
    have hb := (simplePoleExtension_iff D.openComplement hOV p a t.function b).mp h
    obtain ⟨c⟩ := D.adapted x
    let e : AdaptedChart D.component x :=
      { chart := RestrictedAnalyticChart.chart c.chart O
        contains := by rw [RestrictedAnalyticChart.source]; exact ⟨c.contains, hxO⟩
        branches := c.branches
        branches_le := c.branches_le
        label := c.label
        component_equation := by
          intro j y hy
          rw [RestrictedAnalyticChart.source] at hy
          exact c.component_equation j y hy.1 }
    let W : Opens X.space :=
      ⟨(V : Set X.space) ∩ e.chart.val.source, V.isOpen.inter e.chart.val.open_source⟩
    have hWO : W ≤ O := by
      intro y hy
      have he : y ∈ (RestrictedAnalyticChart.chart c.chart O).val.source := hy.2
      rw [RestrictedAnalyticChart.source] at he
      exact he.2
    have hWc : (W : Set X.space) ⊆ c.chart.val.source := by
      intro y hy
      have he : y ∈ (RestrictedAnalyticChart.chart c.chart O).val.source := hy.2
      rw [RestrictedAnalyticChart.source] at he
      exact he.1
    let tW := functionRestrict X hWO t.function
    obtain ⟨q, hq, hqne⟩ := ReducedCoordinateEquation.nonvanishing_factor
      c.chart W hWc (sncBranchCoordinates c) tW
      (fun y => (t.zero_locus ⟨y.val, hWO y.property⟩).trans
        (sncBranchCoordinates_zero D c (hWc y.property)).symm)
      (fun A hA => t.reduced A (hA.trans hWO))
      (fun A hA => t.regular A (hA.trans hWO))
    let Q (z : Coordinates X) : ℂ := (HolomorphicCoordinateFunctions.value c.chart W q z)⁻¹
    have hQ (y : X.space) (hy : y ∈ interior (W : Set X.space)) : AnalyticAt ℂ Q (c.chart.val y) := by
      let yw : W := ⟨y, interior_subset hy⟩
      have hyc := hWc yw.property
      have hz := HolomorphicCoordinateFunctions.coordinate_mem c.chart W yw hyc
      have hn : HolomorphicCoordinateFunctions.value c.chart W q (c.chart.val y) ≠ 0 := by
        rw [HolomorphicCoordinateFunctions.value_at c.chart W q yw hyc]
        exact hqne yw
      exact (HolomorphicCoordinateFunctions.value_analytic c.chart W q _ hz).inv hn
    let bW := formRestrict X hWO p b
    refine ⟨e, HolomorphicLocalScalarProduct.form c.chart hWc Q hQ bW, ?_⟩
    intro z hz
    let y := e.chart.val.symm z
    have hy : y ∈ e.chart.val.source := e.chart.val.map_target hz.1
    let yw : W := ⟨y, (interior_subset hz.2).1⟩
    let yo : O := ⟨y, hWO yw.property⟩
    have hez : e.chart.val y = z := e.chart.val.right_inv hz.1
    have hcz : c.chart.val y = z := hez
    have hzW : z ∈ chartDomain X W e.chart := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
    rw [HolomorphicLocalScalarProduct.formula c.chart hWc Q hQ bW e.chart z hzW]
    change Q (c.chart.val y) • (if z ∈ chartDomain X W e.chart then b.val e.chart z else 0) = _
    rw [if_pos hzW]
    have hby := hb e.chart yo (interior_subset hz.2).2 hy
    change b.val e.chart (e.chart.val y) = tW.val yw • a.val e.chart (e.chart.val y) at hby
    rw [hez] at hby
    rw [hby]
    have ht := congrArg (fun f : HolomorphicFunction X W => f.val yw) hq
    change tW.val yw =
      (CoordinateProductIdeal.equation c.chart W hWc (sncBranchCoordinates c)).val yw * q.val yw at ht
    rw [CoordinateProductIdeal.equation_at, sncBranchCoordinates_product, hcz] at ht
    have hlocal : localEquation c z = localEquation e z := rfl
    have hQval : Q (c.chart.val y) = (q.val yw)⁻¹ :=
      congrArg Inv.inv (HolomorphicCoordinateFunctions.value_at c.chart W q yw (hWc yw.property))
    rw [ht, hlocal, hQval, smul_smul]
    rw [mul_left_comm, inv_mul_cancel₀ (hqne yw), mul_one]
  · intro H x
    obtain ⟨c, b, hb⟩ := H x.val x.property
    let O : Opens X.space :=
      ⟨(V : Set X.space) ∩ c.chart.val.source, V.isOpen.inter c.chart.val.open_source⟩
    let hOV : O ≤ V := fun _ hy => hy.1
    have hOc : (O : Set X.space) ⊆ c.chart.val.source := fun _ hy => hy.2
    let t := sncEquationOn D c O hOc
    refine ⟨O, hOV, ⟨x.property, c.contains⟩, t, b, ?_⟩
    apply (simplePoleExtension_iff D.openComplement hOV p a t.function b).mpr
    intro e y hy he
    have hyc := hOc y.property
    have hz := HolomorphicCoordinateFunctions.coordinate_mem c.chart (O ⊓ D.openComplement)
      ⟨y.val, y.property, hy⟩ hyc
    have hbc := hb _ hz
    have ht : t.function.val y = localEquation c (c.chart.val y.val) := by
      change (CoordinateProductIdeal.equation c.chart O hOc (sncBranchCoordinates c)).val y = _
      rw [CoordinateProductIdeal.equation_at, sncBranchCoordinates_product]
    rw [ht]
    exact HolomorphicLocalScalarProduct.scalar_eq_in_chart b a c.chart e y.val
      (O.isOpen.interior_eq.symm ▸ y.property)
      ((V ⊓ D.openComplement).isOpen.interior_eq.symm ▸ (show y.val ∈ V ⊓ D.openComplement from
        ⟨hOV y.property, hy⟩)) hyc he _ hbc

theorem hypersurfaceLogForms_agrees_snc {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ) :
    hypersurfaceLogarithmicForms (sncAnalyticHypersurface D) V p =
      logarithmicFormSubmodule D V p := by
  ext a
  exact and_congr (hypersurfaceSimplePole_agrees_snc D V p a)
    (hypersurfaceSimplePole_agrees_snc D V (p+1) (formDerivative X (V ⊓ D.openComplement) p a))

#print axioms hypersurfaceLogarithmicForms
#print axioms hypersurfaceLogDifferential_squared
#print axioms hypersurfaceLogDeRham
#print axioms hypersurfaceLogForms_agrees_snc
#print axioms hypersurfaceSimplePole_agrees_snc
#print axioms snc_reducedHypersurfaceEquations

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
