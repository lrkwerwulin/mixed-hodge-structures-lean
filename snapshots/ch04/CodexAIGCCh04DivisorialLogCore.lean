import CodexAIGCLocalHolomorphicLog
import CodexAIGCDivisorialMeromorphicInverse
import CodexAIGCCompletionLocalFractions
import CodexAIGCMeromorphicFractions
import CodexAIGCPeriodicHolomorphicConstants
import CodexAIGCSheafifiedLocalExactness
import CodexAIGCSNCComplementConstantSheaf
import CodexAIGCPetersSteenbrinkCh04HolomorphicFunctions
import CodexAIGCPetersSteenbrinkCh04Sec04LogStructures
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import CodexAIGCHolomorphicFunctionComposition
import CodexAIGCCoordinateHyperplaneDense
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Constructions
import CodexAIGCChartBranchUnit
import Mathlib.Topology.LocallyConstant.Algebra
import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Forget
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The divisorial log structure, actual exponential complex, and group
completion. All sheaves and their maps are fixed on genuine analytic sections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

def divisorialSubmonoid {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) : Submonoid (HolomorphicFunction X V) where
  carrier := {f | ∀ (x : V), x.val ∈ D.openComplement → f.val x ≠ 0}
  one_mem' := by
    intro x hx
    exact one_ne_zero
  mul_mem' := by
    intro a b ha hb x hx
    exact mul_ne_zero (ha x hx) (hb x hx)

def divisorialMonoidPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    TopCat.Presheaf CommMonCat X.space where
  obj V := CommMonCat.of (divisorialSubmonoid D V.unop)
  map u := CommMonCat.ofHom {
    toFun := fun m => ⟨functionRestrict X (leOfHom u.unop) m.val, by
      intro x hx
      exact m.property ⟨x.val, (leOfHom u.unop) x.property⟩ hx⟩
    map_one' := by
      apply Subtype.ext
      exact map_one (functionRestrict X (leOfHom u.unop))
    map_mul' := by
      intro a b
      apply Subtype.ext
      exact map_mul (functionRestrict X (leOfHom u.unop)) a.val b.val }
  map_id := by
    intro V
    ext m x
    rfl
  map_comp := by
    intro U V W f g
    ext m x
    rfl

def divisorialMonoidSheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CommMonoidSheaf X.space := ⟨divisorialMonoidPresheaf D, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
    intro ι U sf hc
    let F := holomorphicRingSheaf X
    let sf' (i : ι) : HolomorphicFunction X (U i) := (sf i).val
    have hc' : TopCat.Presheaf.IsCompatible F.obj U sf' := by
      intro i j
      exact congrArg Subtype.val (hc i j)
    obtain ⟨gl, hg, hu⟩ := F.existsUnique_gluing U sf' hc'
    have hgl : gl ∈ divisorialSubmonoid D (iSup U) := by
      intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
      have hgi := congrArg (fun a : HolomorphicFunction X (U i) => a.val ⟨x.val, hi⟩) (hg i)
      change gl.val x = (sf i).val.val ⟨x.val, hi⟩ at hgi
      rw [hgi]
      exact (sf i).property ⟨x.val, hi⟩ hx
    refine ⟨⟨gl, hgl⟩, ?_, ?_⟩
    · intro i
      apply Subtype.ext
      exact hg i
    · intro gl' hgl'
      apply Subtype.ext
      exact hu gl'.val (fun i => congrArg Subtype.val (hgl' i))⟩

def divisorialPreLog {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    PreLogStructure (holomorphicRingSheaf X) where
  monoid := divisorialMonoidSheaf D
  alpha := ⟨{
    app := fun _ => CommMonCat.ofHom {
      toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    naturality := by intros; rfl }⟩

theorem divisorialPreLog_isLog {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : IsLogStructure (divisorialPreLog D) := by
  let P := divisorialPreLog D
  change IsIso (preLogUnitsComparison P)
  let j : ringUnitsSheaf (holomorphicRingSheaf X) ⟶ preLogUnitsSheaf P := ⟨{
    app := fun V => CommMonCat.ofHom {
      toFun := fun u => ⟨⟨u.val, by
        intro x hx hz
        have h := congrArg (fun a : HolomorphicFunction X V.unop => a.val x) u.val_inv
        change u.val.val x * u.inv.val x = 1 at h
        rw [hz, zero_mul] at h
        exact zero_ne_one h⟩, u.isUnit⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; rfl
      map_mul' := by intros; apply Subtype.ext; apply Subtype.ext; rfl }
    naturality := by intros; ext u; rfl }⟩
  refine ⟨⟨j, ?_, ?_⟩⟩
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro u
    apply Subtype.ext
    apply Subtype.ext
    exact u.property.unit_spec
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro u
    apply Units.ext
    exact u.isUnit.unit_spec

def divisorialLogStructure {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    LogStructure (holomorphicRingSheaf X) :=
  ⟨divisorialPreLog D, divisorialPreLog_isLog D⟩

def divisorialUnitsInclusion {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    ringUnitsSheaf (holomorphicRingSheaf X) ⟶ divisorialMonoidSheaf D where
  hom := {
    app := fun _ => CommMonCat.ofHom {
      toFun := fun u => ⟨u.val, by
        intro x hx hz
        have h := congrArg (fun a : HolomorphicFunction X _ => a.val x) u.val_inv
        change u.val.val x * u.inv.val x = 1 at h
        rw [hz, zero_mul] at h
        exact zero_ne_one h⟩
      map_one' := by apply Subtype.ext; rfl
      map_mul' := by intros; apply Subtype.ext; rfl }
    naturality := by intros; rfl }

def divisorialToMeromorphicUnits {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    divisorialMonoidSheaf D ⟶ ringUnitsSheaf (meromorphicRingSheaf D) where
  hom := {
    app := fun V => CommMonCat.ofHom {
      toFun := fun m => {
        val := ⟨functionRestrict X inf_le_left m.val, by
          intro x
          let c := Classical.choice (D.adapted x.val)
          let O : Opens X.space := V.unop ⊓ ⟨c.chart.val.source, c.chart.val.open_source⟩
          refine ⟨O, inf_le_left, ⟨x.property, c.contains⟩, c,
            (fun y hy => hy.2), 0, functionRestrict X inf_le_left m.val, ?_⟩
          intro y hy
          simp only [pow_zero, one_mul]
          rfl⟩
        inv := ⟨⟨fun x => (m.val.val ⟨x.val,x.property.1⟩)⁻¹, by
          exact (HolomorphicFunctionComposition.map X (V.unop ⊓ D.openComplement)
            (functionRestrict X inf_le_left m.val) Inv.inv
              (fun x => analyticAt_inv (m.property ⟨x.val, x.property.1⟩ x.property.2))).property⟩,
          by exact CodexAIGC.DivisorialMeromorphicInverse.pole D V.unop m.val m.property _ (fun _ => rfl)⟩
        val_inv := by
          apply Subtype.ext
          apply Subtype.ext
          funext x
          exact mul_inv_cancel₀ (m.property ⟨x.val, x.property.1⟩ x.property.2)
        inv_val := by
          apply Subtype.ext
          apply Subtype.ext
          funext x
          exact inv_mul_cancel₀ (m.property ⟨x.val, x.property.1⟩ x.property.2) }
      map_one' := by apply Units.ext; rfl
      map_mul' := by intros; apply Units.ext; rfl }
    naturality := by intros; ext m x; rfl }

private theorem divisorial_meromorphic_local_fraction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (u : (MeromorphicFunction D V)ˣ)
    (x : X.space) (hx : x ∈ V) :
    ∃ (W : Opens X.space) (i : W ⟶ V), x ∈ W ∧
      ∃ a b : divisorialSubmonoid D W,
        (divisorialToMeromorphicUnits D).hom.app (op W) a =
          ((ringUnitsSheaf (meromorphicRingSheaf D)).obj.map i.op u) *
            (divisorialToMeromorphicUnits D).hom.app (op W) b := by
  obtain ⟨W, hWV, hxW, c, hWc, n, g, hg⟩ := u.val.property ⟨x,hx⟩
  have hq : AnalyticOnNhd ℂ (fun z => (localEquation c z)^n) (chartDomain X W c.chart) := by
    intro z hz
    exact (Finset.univ.analyticAt_fun_prod (fun i _ =>
      (ContinuousLinearMap.proj (Fin.castLE c.branches_le i) :
        Coordinates X →L[ℂ] ℂ).analyticAt z)).pow n
  let q := CodexAIGC.HolomorphicCoordinateFunctions.fromCoordinates c.chart W hWc
    (fun z => (localEquation c z)^n) hq
  have hqval (y : W) : q.val y = (localEquation c (c.chart.val y.val))^n :=
    CodexAIGC.HolomorphicCoordinateFunctions.fromCoordinates_at c.chart W hWc _ hq y
  have hqne (y : W) (hy : y.val ∈ D.openComplement) : q.val y ≠ 0 := by
    rw [hqval]
    exact pow_ne_zero _ (CodexAIGC.MeromorphicFractions.equation_ne_zero D c (hWc y.property) hy)
  have hune (y : (V ⊓ D.openComplement : Opens X.space)) : u.val.val.val y ≠ 0 := by
    intro h
    have ht : u.val.val.val y * u.inv.val.val y = 1 :=
      congrArg (fun a : MeromorphicFunction D V => a.val.val y) u.val_inv
    rw [h, zero_mul] at ht
    exact zero_ne_one ht
  let a : divisorialSubmonoid D W := ⟨g, fun y hy => by
    rw [hg y hy]
    exact mul_ne_zero (by rw [← hqval]; exact hqne y hy) (hune _)⟩
  let b : divisorialSubmonoid D W := ⟨q, hqne⟩
  refine ⟨W, homOfLE hWV, hxW, a, b, ?_⟩
  apply Units.ext
  apply Subtype.ext
  apply Subtype.ext
  funext y
  change g.val ⟨y.val, y.property.1⟩ =
    u.val.val.val ⟨y.val, hWV y.property.1, y.property.2⟩ * q.val ⟨y.val, y.property.1⟩
  rw [hg ⟨y.val, y.property.1⟩ y.property.2, hqval, mul_comm]

/-- Both sides use genuine sheafified group completions; on the right completion
of the sheaf of units is canonically the additive form of that group sheaf. -/
theorem divisorial_groupCompletion_meromorphic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    IsIso (groupCompletionMap (divisorialToMeromorphicUnits D)) := by
  apply CodexAIGC.CompletionLocalFractions.isIso
  · intro V m n h
    apply Subtype.ext
    apply CodexAIGC.MeromorphicFractions.restrict_injective D V.unop
    exact congrArg (fun u : (MeromorphicFunction D V.unop)ˣ => u.val.val) h
  · exact divisorial_meromorphic_local_fraction D

def divisorialCharacteristic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : ModuleSheaf ℤ X.space :=
  cokernel (groupCompletionMap (divisorialUnitsInclusion D))


def holomorphicExponential (X : AnalyticManifold) (V : Opens X.space)
    (f : HolomorphicFunction X V) : HolomorphicFunction X V :=
  ⟨fun x => Complex.exp (TateComplexLattice.periodBase * f.val x), by
    exact (HolomorphicFunctionComposition.map X V f
      (fun z => Complex.exp (TateComplexLattice.periodBase * z))
      (fun _ => (analyticAt_const.mul analyticAt_id).cexp')).property⟩

def exponentialDivisorialSection {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (f : HolomorphicFunction X V) : divisorialSubmonoid D V :=
  ⟨holomorphicExponential X V f, by
    intro x hx
    exact Complex.exp_ne_zero _⟩

/-- Sectionwise actual group completion, prior to the required sheafification. -/
abbrev DivisorialGroupRaw {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :=
  Additive (Algebra.GrothendieckGroup (divisorialSubmonoid D V))

private def exponentialAddHom {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) : HolomorphicFunction X V →+ DivisorialGroupRaw D V where
  toFun f := Additive.ofMul (Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V f))
  map_zero' := by
    have h : exponentialDivisorialSection D V 0 = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change Complex.exp (TateComplexLattice.periodBase * (0 : ℂ)) = 1
      rw [mul_zero, Complex.exp_zero]
    change Additive.ofMul (Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V 0)) = 0
    rw [h, map_one]
    rfl
  map_add' := by
    intro f g
    have h : exponentialDivisorialSection D V (f+g) =
        exponentialDivisorialSection D V f * exponentialDivisorialSection D V g := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change Complex.exp (TateComplexLattice.periodBase * (f.val x + g.val x)) =
        Complex.exp (TateComplexLattice.periodBase * f.val x) *
          Complex.exp (TateComplexLattice.periodBase * g.val x)
      rw [mul_add, Complex.exp_add]
    change Additive.ofMul (Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V (f+g))) = _
    rw [h]
    exact congrArg Additive.ofMul
      ((Algebra.GrothendieckGroup.of (M := ↥(divisorialSubmonoid D V))).map_mul
        (exponentialDivisorialSection D V f) (exponentialDivisorialSection D V g))

def exponentialRaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) : HolomorphicFunction X V →ₗ[ℤ] DivisorialGroupRaw D V where
  toFun f := Additive.ofMul
    (Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V f))
  map_add' := by intro a b; exact map_add (exponentialAddHom D V) a b
  map_smul' := by intro r a; exact map_zsmul (exponentialAddHom D V) r a

def holomorphicIntegerPresheaf (X : AnalyticManifold) :
    TopCat.Presheaf (ModuleCat ℤ) X.space where
  obj V := ModuleCat.of ℤ (HolomorphicFunction X V.unop)
  map u := ModuleCat.ofHom {
    toFun := functionRestrict X (leOfHom u.unop)
    map_add' := by intros; apply Subtype.ext; rfl
    map_smul' := by intros; apply Subtype.ext; rfl }
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

def holomorphicIntegerSheaf (X : AnalyticManifold) : ModuleSheaf ℤ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℤ)).obj
    (holomorphicIntegerPresheaf X)

def exponentialPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    holomorphicIntegerPresheaf X ⟶ groupCompletionPresheaf (divisorialMonoidSheaf D) where
  app V := ModuleCat.ofHom {
    toFun := exponentialRaw D V.unop
    map_add' := by intro a b; exact map_add (exponentialRaw D V.unop) a b
    map_smul' := by intro r a; exact map_smul (exponentialRaw D V.unop) r a }
  naturality := by
    intro V W u
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    let M := ↥(divisorialSubmonoid D V.unop)
    let N := ↥(divisorialSubmonoid D W.unop)
    let φ : M →* Algebra.GrothendieckGroup N :=
      Algebra.GrothendieckGroup.of.comp ((divisorialMonoidPresheaf D).map u).hom
    have h : (Algebra.GrothendieckGroup.lift φ).comp Algebra.GrothendieckGroup.of = φ :=
      (Algebra.GrothendieckGroup.lift (M := M) (G := Algebra.GrothendieckGroup N)).symm_apply_apply φ
    have hv := DFunLike.congr_fun h (exponentialDivisorialSection D V.unop f)
    have he : exponentialDivisorialSection D W.unop
        (functionRestrict X (leOfHom u.unop) f) =
      ((divisorialMonoidPresheaf D).map u) (exponentialDivisorialSection D V.unop f) := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      rfl
    change Additive.ofMul (Algebra.GrothendieckGroup.of
        (exponentialDivisorialSection D W.unop (functionRestrict X (leOfHom u.unop) f))) =
      Additive.ofMul ((Algebra.GrothendieckGroup.lift φ)
        (Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V.unop f)))
    exact congrArg Additive.ofMul ((congrArg Algebra.GrothendieckGroup.of he).trans hv.symm)

def exponentialSheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    holomorphicIntegerSheaf X ⟶ groupCompletionSheaf (divisorialMonoidSheaf D) :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℤ)).map
    (exponentialPresheaf D)

private def integralConstantsPresheaf (X : AnalyticManifold) :
    (Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℤ ℤ) ⟶ holomorphicIntegerPresheaf X where
  app V := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (1 : HolomorphicFunction X V.unop))
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ℤ at r
    change r • (1 : HolomorphicFunction X W.unop) =
      functionRestrict X (leOfHom f.unop) (r • (1 : HolomorphicFunction X V.unop))
    rw [map_zsmul, map_one]

private theorem exponential_constants_zero {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : integralConstantsPresheaf X ≫ exponentialPresheaf D = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ℤ at r
  change exponentialRaw D V.unop (r • (1 : HolomorphicFunction X V.unop)) = 0
  have h : exponentialDivisorialSection D V.unop (r • (1 : HolomorphicFunction X V.unop)) = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change Complex.exp (TateComplexLattice.periodBase * (r • (1 : ℂ))) = 1
    refine (CodexAIGC.PeriodicHolomorphicConstants.exp_eq_one _).2 ⟨r, ?_⟩
    rw [zsmul_eq_mul, mul_one]
  change Additive.ofMul (Algebra.GrothendieckGroup.of
      (exponentialDivisorialSection D V.unop (r • (1 : HolomorphicFunction X V.unop)))) = 0
  rw [h, map_one]
  rfl

private theorem exp_eq_one_of_raw_zero {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (f : HolomorphicFunction X V) (h : exponentialRaw D V f = 0) :
    ∀ x : V, Complex.exp (TateComplexLattice.periodBase * f.val x) = 1 := by
  apply CodexAIGC.PeriodicHolomorphicConstants.eq_one_of_dense D f
  intro x hx
  let M := ↥(divisorialSubmonoid D V)
  let eval : M →* ℂˣ :=
    { toFun a := Units.mk0 (a.val.val x) (a.property x hx)
      map_one' := by apply Units.ext; rfl
      map_mul' := by intros; apply Units.ext; rfl }
  have h0 : Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V f) = 1 := h
  let E := Algebra.GrothendieckGroup.lift (M := M) (G := ℂˣ)
  have he := DFunLike.congr_fun (E.symm_apply_apply eval) (exponentialDivisorialSection D V f)
  change E eval (Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V f)) =
    eval (exponentialDivisorialSection D V f) at he
  rw [h0, map_one] at he
  exact (congrArg Units.val he).symm

private theorem exponential_local_preimages {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.space)
      (kernel.lift (exponentialPresheaf D) (integralConstantsPresheaf X)
        (exponential_constants_zero D)) where
  imageSieve_mem {U} s := by
    intro x hx
    let d := exponentialPresheaf D
    let c := integralConstantsPresheaf X
    let inc := kernel.ι d
    let a : HolomorphicFunction X U := inc.app (op U) s
    have ha : exponentialRaw D U a = 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition d) (op U)) s
    let y : U := ⟨x, hx⟩
    obtain ⟨n, hn⟩ := CodexAIGC.PeriodicHolomorphicConstants.locally_integer a
      (exp_eq_one_of_raw_zero D U a ha) y
    obtain ⟨N, hN, hNo, hyN⟩ := mem_nhds_iff.mp hn
    let V : Opens X.space := ⟨Subtype.val '' N, U.isOpen.isOpenMap_subtype_val _ hNo⟩
    have hVU : V ≤ U := by
      rintro _ ⟨w, _, rfl⟩
      exact w.property
    have hxV : x ∈ V := ⟨y, hyN, rfl⟩
    refine ⟨V, homOfLE hVU, ⟨n, ?_⟩, hxV⟩
    apply (ModuleCat.mono_iff_injective (inc.app (op V))).mp inferInstance
    have hf := ConcreteCategory.congr_hom
      (NatTrans.congr_app (kernel.lift_ι d c (exponential_constants_zero D)) (op V)) n
    have hn' := ConcreteCategory.congr_hom (inc.naturality (homOfLE hVU).op) s
    apply hf.trans
    refine Eq.trans ?_ hn'.symm
    change n • (1 : HolomorphicFunction X V) = functionRestrict X hVU a
    apply Subtype.ext
    funext w
    obtain ⟨w', hw', he⟩ := w.property
    have hw : (⟨w.val, hVU w.property⟩ : U) = w' := Subtype.ext he.symm
    change n • (1 : ℂ) = a.val ⟨w.val, hVU w.property⟩
    rw [hw, zsmul_eq_mul, mul_one]
    exact (hN hw').symm

private theorem exponential_local_injectivity {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.space)
      (kernel.lift (exponentialPresheaf D) (integralConstantsPresheaf X)
        (exponential_constants_zero D)) where
  equalizerSieve_mem {U} a b h := by
    intro x hx
    change ℤ at a b
    let d := exponentialPresheaf D
    let c := integralConstantsPresheaf X
    let inc := kernel.ι d
    have ha (r : ℤ) :
        inc.app U ((kernel.lift d c (exponential_constants_zero D)).app U r) =
          r • (1 : HolomorphicFunction X U.unop) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (kernel.lift_ι d c (exponential_constants_zero D)) U) r
    have h1 := congrArg (fun r => inc.app U r) h
    rw [ha, ha] at h1
    have h2 := congrArg (fun f : HolomorphicFunction X U.unop => f.val ⟨x, hx⟩) h1
    change a • (1 : ℂ) = b • (1 : ℂ) at h2
    simp only [zsmul_eq_mul, mul_one] at h2
    have hab := Int.cast_injective (α := ℂ) h2
    exact ⟨U.unop, 𝟙 U.unop, by subst b; rfl, hx⟩

theorem exponential_kernel {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Nonempty (kernel (exponentialSheaf D) ≅ constantSheaf ℤ X.space) := by
  letI := exponential_local_preimages D
  letI := exponential_local_injectivity D
  have h := CodexAIGC.SheafifiedLocalExactness.kernel_of_local_bijectivity ℤ X.space
    (integralConstantsPresheaf X) (exponentialPresheaf D) (exponential_constants_zero D)
  exact ⟨(limit.isoLimitCone ⟨_, h⟩)⟩

private def exponentialUnit {X : AnalyticManifold} (V : Opens X.space)
    (f : HolomorphicFunction X V) : (HolomorphicFunction X V)ˣ :=
  Units.mkOfMulEqOne (holomorphicExponential X V f) (holomorphicExponential X V (-f)) (by
    apply Subtype.ext
    funext x
    change Complex.exp (TateComplexLattice.periodBase * f.val x) *
      Complex.exp (TateComplexLattice.periodBase * (-f.val x)) = 1
    rw [← Complex.exp_add, ← mul_add, add_neg_cancel, mul_zero, Complex.exp_zero])

private theorem group_completion_of_surjective {G : Type} [CommGroup G] :
    Function.Surjective (Algebra.GrothendieckGroup.of (M := G)) := by
  let C := Algebra.GrothendieckGroup G
  let o : G →* C := Algebra.GrothendieckGroup.of
  let E := Algebra.GrothendieckGroup.lift (M := G) (G := G)
  let q := E (MonoidHom.id G)
  have hq : q.comp o = MonoidHom.id G := E.symm_apply_apply _
  have h : o.comp q = MonoidHom.id C := by
    apply (Algebra.GrothendieckGroup.lift (M := G) (G := C)).symm.injective
    change (o.comp q).comp o = (MonoidHom.id C).comp o
    rw [MonoidHom.comp_assoc, hq, MonoidHom.comp_id, MonoidHom.id_comp]
  intro c
  exact ⟨q c, DFunLike.congr_fun h c⟩

private def exponentialUnitsAdd {X : AnalyticManifold} (V : Opens X.space) :
    HolomorphicFunction X V →+ Additive (Algebra.GrothendieckGroup (HolomorphicFunction X V)ˣ) :=
  (Algebra.GrothendieckGroup.of (M := (HolomorphicFunction X V)ˣ)).toAdditive.comp
    { toFun := fun f => Additive.ofMul (exponentialUnit V f)
      map_zero' := by
        change exponentialUnit V 0 = 1
        apply Units.ext
        apply Subtype.ext
        funext x
        change Complex.exp (TateComplexLattice.periodBase * (0 : ℂ)) = 1
        rw [mul_zero, Complex.exp_zero]
      map_add' := by
        intro f g
        change exponentialUnit V (f + g) = exponentialUnit V f * exponentialUnit V g
        apply Units.ext
        apply Subtype.ext
        funext x
        change Complex.exp (TateComplexLattice.periodBase * (f.val x + g.val x)) =
          Complex.exp (TateComplexLattice.periodBase * f.val x) *
            Complex.exp (TateComplexLattice.periodBase * g.val x)
        rw [mul_add, Complex.exp_add] }

private def exponentialUnitsPresheaf (X : AnalyticManifold) :
    holomorphicIntegerPresheaf X ⟶ groupCompletionPresheaf (ringUnitsSheaf (holomorphicRingSheaf X)) where
  app V := ModuleCat.ofHom (exponentialUnitsAdd V.unop).toIntLinearMap
  naturality := by
    intro V W u
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    let A := (HolomorphicFunction X V.unop)ˣ
    let B := (HolomorphicFunction X W.unop)ˣ
    let F : A →* B := ((ringUnitsPresheaf (holomorphicRingSheaf X)).map u).hom
    let Q : A →* Algebra.GrothendieckGroup B := Algebra.GrothendieckGroup.of.comp F
    let E := Algebra.GrothendieckGroup.lift (M := A) (G := Algebra.GrothendieckGroup B)
    have h := DFunLike.congr_fun (E.symm_apply_apply Q) (exponentialUnit V.unop f)
    have he : exponentialUnit W.unop (functionRestrict X (leOfHom u.unop) f) =
        F (exponentialUnit V.unop f) := by
      apply Units.ext
      apply Subtype.ext
      rfl
    change Algebra.GrothendieckGroup.of
      (exponentialUnit W.unop (functionRestrict X (leOfHom u.unop) f)) =
      E Q (Algebra.GrothendieckGroup.of (exponentialUnit V.unop f))
    exact (congrArg Algebra.GrothendieckGroup.of he).trans h.symm

private theorem exponential_factors_units {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    exponentialPresheaf D = exponentialUnitsPresheaf X ≫
      Functor.whiskerRight (divisorialUnitsInclusion D).hom monoidGroupCompletionFunctor := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let A := (HolomorphicFunction X V.unop)ˣ
  let B := ↥(divisorialSubmonoid D V.unop)
  let F : A →* B := ((divisorialUnitsInclusion D).hom.app V).hom
  let Q : A →* Algebra.GrothendieckGroup B := Algebra.GrothendieckGroup.of.comp F
  let E := Algebra.GrothendieckGroup.lift (M := A) (G := Algebra.GrothendieckGroup B)
  have h := DFunLike.congr_fun (E.symm_apply_apply Q) (exponentialUnit V.unop f)
  have he : exponentialDivisorialSection D V.unop f = F (exponentialUnit V.unop f) := by
    apply Subtype.ext
    rfl
  change Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V.unop f) =
    E Q (Algebra.GrothendieckGroup.of (exponentialUnit V.unop f))
  exact (congrArg Algebra.GrothendieckGroup.of he).trans h.symm

private theorem exponential_units_local_surjective (X : AnalyticManifold) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.space) (exponentialUnitsPresheaf X) where
  imageSieve_mem {U} s := by
    intro x hx
    let A := (HolomorphicFunction X U)ˣ
    change Additive (Algebra.GrothendieckGroup A) at s
    obtain ⟨v, hv⟩ := group_completion_of_surjective (G := A) (Additive.toMul s)
    have hvx : v.val.val ⟨x, hx⟩ ≠ 0 := by
      intro h
      have he := congrArg (fun a : HolomorphicFunction X U => a.val ⟨x, hx⟩) v.val_inv
      change v.val.val ⟨x, hx⟩ * v.inv.val ⟨x, hx⟩ = 1 at he
      rw [h, zero_mul] at he
      exact zero_ne_one he
    obtain ⟨V, hxV, hVU, g, hg⟩ := CodexAIGCLocalHolomorphicLog.local_preimage v.val ⟨x, hx⟩ hvx
    refine ⟨V, homOfLE hVU, ⟨g, ?_⟩, hxV⟩
    let B := (HolomorphicFunction X V)ˣ
    let F : A →* B := ((ringUnitsPresheaf (holomorphicRingSheaf X)).map (homOfLE hVU).op).hom
    let Q : A →* Algebra.GrothendieckGroup B := Algebra.GrothendieckGroup.of.comp F
    let E := Algebra.GrothendieckGroup.lift (M := A) (G := Algebra.GrothendieckGroup B)
    have he : exponentialUnit V g = F v := by
      apply Units.ext
      apply Subtype.ext
      funext y
      exact hg y
    change Algebra.GrothendieckGroup.of (exponentialUnit V g) = E Q (Additive.toMul s)
    rw [← hv, he]
    exact (DFunLike.congr_fun (E.symm_apply_apply Q) v).symm

theorem exponential_cokernel {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Nonempty (cokernel (exponentialSheaf D) ≅ divisorialCharacteristic D) := by
  let F := CodexAIGC.SheafifiedLocalExactness.sheafify ℤ X.space
  let c := exponentialUnitsPresheaf X
  let u := F.map c
  let j := groupCompletionMap (divisorialUnitsInclusion D)
  letI := exponential_units_local_surjective X
  letI : Sheaf.IsLocallySurjective u :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff (Opens.grothendieckTopology X.space) c).mpr
      inferInstance
  letI : Epi u := Sheaf.epi_of_isLocallySurjective _
  have h : exponentialSheaf D = u ≫ j := by
    change F.map (exponentialPresheaf D) = F.map c ≫
      F.map (Functor.whiskerRight (divisorialUnitsInclusion D).hom monoidGroupCompletionFunctor)
    rw [← F.map_comp, exponential_factors_units]
  exact ⟨colimit.isoColimitCocone ⟨_, isCokernelEpiComp (cokernelIsCokernel j) u h⟩⟩

theorem constant_directImage_open {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (constantSheaf ℤ X.space ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion).obj
        (constantSheaf ℤ (TopCat.of D.openComplement))) := by 
  letI := CodexAIGC.SNCComplementConstantSheaf.unit_isIso ℤ D
  exact ⟨asIso (CodexAIGC.CoefficientContinuousCore.sheafUnit ℤ D.inclusion)⟩



/-- Actual two-term complex [O_X --exp(2 pi i -)--> M^gp] in degrees 0,1. -/
def exponentialComplex {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Complex ℤ X.space :=
  extendNat (CochainComplex.of
    (fun n : ℕ => if n=0 then holomorphicIntegerSheaf X
      else if n=1 then groupCompletionSheaf (divisorialMonoidSheaf D) else
        (CategoryTheory.constantSheaf (Opens.grothendieckTopology X.space)
          (ModuleCat ℤ)).obj (ModuleCat.of ℤ (Fin 0 → ℤ)))
    (fun n => if h : n=0 then
      eqToHom (by subst n; simp) ≫ exponentialSheaf D ≫ eqToHom (by subst n; simp)
      else 0) (by
        intro n
        have hn : n+1 ≠ 0 := by omega
        simp only [dif_neg hn, comp_zero]))



/-- Tensor product is over Z; Q acts through its genuine left tensor factor. -/
abbrev DivisorialGroupRationalRaw {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :=
  ℚ ⊗[ℤ] DivisorialGroupRaw D V

def exponentialRationalRaw {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    HolomorphicFunction X V →ₗ[ℚ] DivisorialGroupRationalRaw D V where
  toFun f := (1 : ℚ) ⊗ₜ[ℤ] exponentialRaw D V f
  map_add' := by
    intro a b
    rw [map_add, TensorProduct.tmul_add]
  map_smul' := by
    intro r a
    let L : HolomorphicFunction X V →+ DivisorialGroupRationalRaw D V :=
      ((TensorProduct.mk ℤ ℚ (DivisorialGroupRaw D V) 1).toAddMonoidHom).comp
        (exponentialRaw D V).toAddMonoidHom
    exact map_rat_smul L r a

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

section DivisorialOrderRestrictionProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.DivisorialOrderRestriction
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  {V W : Opens X.space} (h : W ≤ V)

def monoidMap : divisorialSubmonoid D V →* divisorialSubmonoid D W :=
  ((divisorialMonoidSheaf D).obj.map (homOfLE h).op).hom

theorem monoidMap_val (m : divisorialSubmonoid D V) :
    (monoidMap D h m).val = functionRestrict X h m.val := rfl

def groupMap : DivisorialGroupRaw D V →ₗ[ℤ] DivisorialGroupRaw D W :=
  ((groupCompletionPresheaf (divisorialMonoidSheaf D)).map (homOfLE h).op).hom

theorem groupMap_of (m : divisorialSubmonoid D V) :
    groupMap D h (Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
      Additive.ofMul (Algebra.GrothendieckGroup.of (monoidMap D h m)) := by
  let u : divisorialSubmonoid D V →* Algebra.GrothendieckGroup (divisorialSubmonoid D W) :=
    (Algebra.GrothendieckGroup.of : divisorialSubmonoid D W →*
      Algebra.GrothendieckGroup (divisorialSubmonoid D W)).comp (monoidMap D h)
  have he := (Algebra.GrothendieckGroup.lift (M := divisorialSubmonoid D V)
    (G := Algebra.GrothendieckGroup (divisorialSubmonoid D W))).symm_apply_apply u
  change (Algebra.GrothendieckGroup.lift u).comp Algebra.GrothendieckGroup.of = u at he
  have hv := congrArg (fun q : divisorialSubmonoid D V →*
    Algebra.GrothendieckGroup (divisorialSubmonoid D W) => q m) he
  exact congrArg Additive.ofMul hv
end CodexAIGC.DivisorialOrderRestriction
end DivisorialOrderRestrictionProof

section CodexAIGCCoordinateMonomialOrderProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set
open scoped Topology

namespace CodexAIGC.CoordinateMonomialOrder

open AlternatingCoordinateExpansion

private theorem order_power_unit (n : ℕ) (v : ℂ → ℂ)
    (ha : AnalyticAt ℂ v 0) (hn : v 0 ≠ 0) :
    analyticOrderAt (fun t : ℂ => t ^ n * v t) 0 = (n : ℕ∞) := by
  have hid : AnalyticAt ℂ (id : ℂ → ℂ) 0 := analyticAt_id
  change analyticOrderAt ((id : ℂ → ℂ) ^ n * v) 0 = _
  rw [analyticOrderAt_mul (hid.pow n) ha, analyticOrderAt_pow hid, analyticOrderAt_id,
    ha.analyticOrderAt_eq_zero.mpr hn, add_zero, nsmul_one]

set_option maxHeartbeats 260000 in
/-- The exponent of a branch through the center is determined by the germ.
The remaining coordinates can vanish at the center or be units there. -/
theorem exponent_unique {d : ℕ} {ι : Type} [Fintype ι]
    (j : ι → Fin d) (hj : Function.Injective j) (x : E d) (i : ι) (hx : x (j i) = 0)
    (k l : ι → ℕ) (u v : E d → ℂ) (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x)
    (hun : u x ≠ 0) (hvn : v x ≠ 0)
    (he : (fun z => (∏ a, z (j a) ^ k a) * u z) =ᶠ[𝓝 x]
      (fun z => (∏ a, z (j a) ^ l a) * v z)) : k i = l i := by
  classical
  let S := CoordinateHyperplaneDense.regular (j i)
  have hxS : x ∈ closure S := by
    dsimp only [S]
    rw [CoordinateHyperplaneDense.closure_regular]
    exact hx
  haveI : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hxS
  have H : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ u y ∧ AnalyticAt ℂ v y ∧
      u y ≠ 0 ∧ v y ≠ 0 ∧
      (fun z => (∏ a, z (j a) ^ k a) * u z) =ᶠ[𝓝 y]
        (fun z => (∏ a, z (j a) ^ l a) * v z) :=
    hu.eventually_analyticAt.and (hv.eventually_analyticAt.and
      ((hu.continuousAt.eventually_ne hun).and ((hv.continuousAt.eventually_ne hvn).and
        he.eventuallyEq_nhds)))
  obtain ⟨y, ⟨huy, hvy, huny, hvny, hey⟩, hy⟩ :=
    ((H.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[S] x, y ∈ S)).exists
  let A (t : ℂ) : E d := y + t • (Pi.single (j i) 1 : E d)
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hA0 : A 0 = y := by simp [A]
  have hAi (t : ℂ) : A t (j i) = t := by
    have hi : y (j i) = 0 := hy.1
    simp [A, hi]
  have hAo (t : ℂ) (a : ι) (ha : a ≠ i) : A t (j a) = y (j a) := by
    have hne : j a ≠ j i := fun h => ha (hj h)
    simp [A, hne]
  let C (n : ι → ℕ) := ∏ a ∈ Finset.univ.erase i, y (j a) ^ n a
  have hC (n : ι → ℕ) : C n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun a ha =>
      pow_ne_zero _ (hy.2 (j a) (fun ha' => (Finset.mem_erase.mp ha).1 (hj ha'))))
  have hsplit (n : ι → ℕ) (t : ℂ) : (∏ a, A t (j a) ^ n a) = t ^ n i * C n := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hAi]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    rw [hAo _ a (Finset.mem_erase.mp ha).1]
  have hT := hA.continuousAt.tendsto
  rw [hA0] at hT
  have hh : (fun t : ℂ => t ^ k i * (C k * u (A t))) =ᶠ[𝓝 0]
      (fun t : ℂ => t ^ l i * (C l * v (A t))) := by
    filter_upwards [hT.eventually hey] with t ht
    change (∏ a, A t (j a) ^ k a) * u (A t) = (∏ a, A t (j a) ^ l a) * v (A t) at ht
    simpa only [hsplit, mul_assoc] using ht
  have hKu : AnalyticAt ℂ (fun t : ℂ => C k * u (A t)) 0 :=
    analyticAt_const.mul (huy.comp_of_eq hA hA0)
  have hLv : AnalyticAt ℂ (fun t : ℂ => C l * v (A t)) 0 :=
    analyticAt_const.mul (hvy.comp_of_eq hA hA0)
  have hKu0 : C k * u (A 0) ≠ 0 := by rw [hA0]; exact mul_ne_zero (hC _) huny
  have hLv0 : C l * v (A 0) ≠ 0 := by rw [hA0]; exact mul_ne_zero (hC _) hvny
  have horder := analyticOrderAt_congr hh
  rw [order_power_unit _ _ hKu hKu0, order_power_unit _ _ hLv hLv0] at horder
  exact ENat.coe_inj.mp horder

end CodexAIGC.CoordinateMonomialOrder

#print axioms CodexAIGC.CoordinateMonomialOrder.exponent_unique
end CodexAIGCCoordinateMonomialOrderProof

section CodexAIGCDivisorialOrderInChartProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.DivisorialOrderInChart

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}

abbrev coord (c : AdaptedChart D.component x) (i : Fin c.branches) : Fin X.dimension :=
  Fin.castLE c.branches_le i

theorem coord_injective (c : AdaptedChart D.component x) : Function.Injective (coord c) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin X.dimension => i.val) h)

/-- A factorization in the chosen chart, with its exponent at each coordinate branch. -/
def GermFactor (V : Opens X.space) (a : HolomorphicFunction X V) (c : AdaptedChart D.component x)
    (k : Fin c.branches → ℕ) (u : Coordinates X → ℂ) : Prop :=
  AnalyticAt ℂ u (c.chart.val x) ∧ u (c.chart.val x) ≠ 0 ∧
    value c.chart V a =ᶠ[𝓝 (c.chart.val x)] (fun z => (∏ i, z (coord c i) ^ k i) * u z)

theorem factor {V : Opens X.space} (m : HolomorphicFunction X V)
    (hn : ∀ y : V, y.val ∈ D.openComplement → m.val y ≠ 0)
    (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ k u, GermFactor V m c k u :=
  DivisorialMeromorphicInverse.chart_factor D V m hn ⟨x,hx⟩ c

theorem same_chart {V : Opens X.space} {m : HolomorphicFunction X V} (c : AdaptedChart D.component x)
    {k l : Fin c.branches → ℕ} {u v : Coordinates X → ℂ}
    (hk : GermFactor V m c k u) (hl : GermFactor V m c l v)
    (i : Fin c.branches) (hi : c.chart.val x (coord c i) = 0) : k i = l i :=
  CoordinateMonomialOrder.exponent_unique (coord c) (coord_injective c) (c.chart.val x) i hi
    k l u v hk.1 hl.1 hk.2.1 hl.2.1 (hk.2.2.symm.trans hl.2.2)

theorem value_transition (V : Opens X.space) (a : HolomorphicFunction X V) (e f : Chart X)
    (z : Coordinates X) (he : z ∈ chartDomain X V e) (hf : e.val.symm z ∈ f.val.source) :
    value e V a =ᶠ[𝓝 z] (fun w => value f V a (f.val (e.val.symm w))) := by
  have hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' (interior (V : Set X.space) ∩ f.val.source) :=
    ⟨he.1, he.2, hf⟩
  have ho : IsOpen (e.val.target ∩ e.val.symm ⁻¹' (interior (V : Set X.space) ∩ f.val.source)) :=
    e.val.isOpen_inter_preimage_symm (isOpen_interior.inter f.val.open_source)
  filter_upwards [ho.mem_nhds hz] with w hw
  rw [value_from_coordinates e V a w ⟨hw.1,hw.2.1⟩]
  exact (value_at f V a ⟨e.val.symm w, interior_subset hw.2.1⟩ hw.2.2).symm

private theorem power_exp_unique {z : Coordinates X} (i : Fin X.dimension) (hi : z i = 0)
    (k l : ℕ) (u v : Coordinates X → ℂ) (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z)
    (hun : u z ≠ 0) (hvn : v z ≠ 0)
    (he : (fun w => w i ^ k * u w) =ᶠ[𝓝 z] (fun w => w i ^ l * v w)) : k = l := by
  let j : Unit → Fin X.dimension := fun _ => i
  have hj : Function.Injective j := fun _ _ _ => Subsingleton.elim _ _
  have h : (fun w => (∏ s : Unit, w (j s) ^ (fun _ : Unit => k) s) * u w) =ᶠ[𝓝 z]
      (fun w => (∏ s : Unit, w (j s) ^ (fun _ : Unit => l) s) * v w) := by
    filter_upwards [he] with w hw
    simpa [j] using hw
  exact CoordinateMonomialOrder.exponent_unique j hj z () hi
    (fun _ => k) (fun _ => l) u v hu hv hun hvn h

set_option maxHeartbeats 520000 in
/-- Exponents for the same component are equal in any two adapted charts. -/
theorem across_charts {V : Opens X.space} {a : HolomorphicFunction X V} (hx : x ∈ V)
    (c d : AdaptedChart D.component x) {k : Fin c.branches → ℕ} {l : Fin d.branches → ℕ}
    {u v : Coordinates X → ℂ} (hk : GermFactor V a c k u) (hl : GermFactor V a d l v)
    (i : Fin c.branches) (j : Fin d.branches) (hlabel : c.label i = d.label j)
    (hi : c.chart.val x (coord c i) = 0) : k i = l j := by
  classical
  let e := c.chart
  let f := d.chart
  let z₀ := e.val x
  let τ (w : Coordinates X) := f.val (e.val.symm w)
  have hz₀ : z₀ ∈ chartDomain X V e := coordinate_mem e V ⟨x,hx⟩ c.contains
  have hd₀ : e.val.symm z₀ ∈ f.val.source := by
    change e.val.symm (e.val x) ∈ f.val.source
    rw [e.val.left_inv c.contains]
    exact d.contains
  have hτ₀ : τ z₀ = f.val x := congrArg f.val (e.val.left_inv c.contains)
  have hτ : AnalyticAt ℂ τ z₀ := X.analytic_transition e.val e.property f.val f.property z₀ ⟨hz₀.1,hd₀⟩
  have hτt := hτ.continuousAt.tendsto
  rw [hτ₀] at hτt
  have hk' : value e V a =ᶠ[𝓝 z₀] (fun z => (∏ i, z (coord c i) ^ k i) * u z) := hk.2.2
  have hl' : value f V a =ᶠ[𝓝 (f.val x)] (fun z => (∏ i, z (coord d i) ^ l i) * v z) := hl.2.2
  have hdom : ∀ᶠ w in 𝓝 z₀, w ∈ chartDomain X V e ∧ e.val.symm w ∈ f.val.source := by
    have hopen : IsOpen (e.val.target ∩ e.val.symm ⁻¹' (interior (V : Set X.space) ∩ f.val.source)) :=
      e.val.isOpen_inter_preimage_symm (isOpen_interior.inter f.val.open_source)
    have hmem : z₀ ∈ e.val.target ∩ e.val.symm ⁻¹' (interior (V : Set X.space) ∩ f.val.source) :=
      ⟨hz₀.1,hz₀.2,hd₀⟩
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩
  let S := CoordinateHyperplaneDense.regular (coord c i)
  have hzS : z₀ ∈ closure S := by
    dsimp only [S]
    rw [CoordinateHyperplaneDense.closure_regular]
    exact hi
  haveI : NeBot (𝓝[S] z₀) := mem_closure_iff_nhdsWithin_neBot.mp hzS
  have ha := hk.1.eventually_analyticAt.and
    ((hk.1.continuousAt.eventually_ne hk.2.1).and hk'.eventuallyEq_nhds)
  have hb := hτt.eventually (hl.1.eventually_analyticAt.and
    ((hl.1.continuousAt.eventually_ne hl.2.1).and hl'.eventuallyEq_nhds))
  obtain ⟨z, ⟨⟨⟨hz, hdz⟩, ⟨hua, hun, hfa⟩, ⟨hva, hvn, hfb⟩⟩, hreg⟩⟩ :=
    (((hdom.and (ha.and hb)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[S] z₀, y ∈ S)).exists
  let y := e.val.symm z
  have hyc : y ∈ e.val.source := e.val.map_target hz.1
  have hyz : e.val y = z := e.val.right_inv hz.1
  have hyi : y ∈ D.component (c.label i) :=
    (c.component_equation (c.label i) y hyc).mpr ⟨i,rfl,by rw [hyz]; exact hreg.1⟩
  have hjzero : f.val y (coord d j) = 0 := by
    have hyj : y ∈ D.component (d.label j) := hlabel ▸ hyi
    obtain ⟨b,hb,hz⟩ := (d.component_equation (d.label j) y hdz).mp hyj
    simpa only [d.label.injective hb] using hz
  have hdo (b : Fin d.branches) (hbi : b ≠ j) : τ z (coord d b) ≠ 0 := by
    intro hbr
    have hyb := (d.component_equation (d.label b) y hdz).mpr ⟨b,rfl,hbr⟩
    obtain ⟨p,hp,hpz⟩ := (c.component_equation (d.label b) y hyc).mp hyb
    have hpz' : z (coord c p) = 0 := by
      have he : e.val y (coord c p) = 0 := hpz
      rwa [hyz] at he
    have hpi : p = i := by
      by_contra hne
      exact (hreg.2 _ (fun he => hne (coord_injective c he))) hpz'
    exact hbi (d.label.injective (hp.symm.trans ((congrArg c.label hpi).trans hlabel)))
  obtain ⟨b,hb,_,r,hr,hrn,hre⟩ := ChartBranchUnit.exists_unit e f (coord c) (coord d)
    c.label d.label D.component y hyc hdz c.component_equation d.component_equation j hjzero
  have hbi : b = i := c.label.injective (hb.trans hlabel.symm)
  have hrz : AnalyticAt ℂ r z := by simpa only [hyz] using hr
  have hrnz : r z ≠ 0 := by simpa only [hyz] using hrn
  have hre' : (fun w => τ w (coord d j)) =ᶠ[𝓝 z] (fun w => w (coord c i) * r w) := by
    simpa only [hyz,hbi] using hre
  have hτz : AnalyticAt ℂ τ z := X.analytic_transition e.val e.property f.val f.property z ⟨hz.1,hdz⟩
  let p (w : Coordinates X) := (∏ a ∈ Finset.univ.erase i, w (coord c a) ^ k a) * u w
  let q (w : Coordinates X) := r w ^ l j *
    ((∏ b ∈ Finset.univ.erase j, τ w (coord d b) ^ l b) * v (τ w))
  have hp : AnalyticAt ℂ p z := by
    exact ((Finset.univ.erase i).analyticAt_fun_prod (fun a _ =>
      ((ContinuousLinearMap.proj (coord c a) : Coordinates X →L[ℂ] ℂ).analyticAt _).pow _)).mul hua
  have hq : AnalyticAt ℂ q z := by
    apply (hrz.pow _).mul
    exact ((Finset.univ.erase j).analyticAt_fun_prod (fun b _ =>
      (((ContinuousLinearMap.proj (coord d b) : Coordinates X →L[ℂ] ℂ).analyticAt _).comp hτz).pow _)).mul
        (hva.comp hτz)
  have hpn : p z ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun b hb =>
    pow_ne_zero _ (hreg.2 _ (fun he => (Finset.mem_erase.mp hb).1 (coord_injective c he))))) hun
  have hqn : q z ≠ 0 := mul_ne_zero (pow_ne_zero _ hrnz)
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun b hb =>
      pow_ne_zero _ (hdo b (Finset.mem_erase.mp hb).1))) hvn)
  have hp' : value e V a =ᶠ[𝓝 z] (fun w => w (coord c i) ^ k i * p w) := by
    filter_upwards [hfa] with w hw
    rw [hw]
    have hprod := Finset.mul_prod_erase Finset.univ (fun a : Fin c.branches => w (coord c a) ^ k a)
      (Finset.mem_univ i)
    rw [← hprod,mul_assoc]
  have hq' : value e V a =ᶠ[𝓝 z] (fun w => w (coord c i) ^ l j * q w) := by
    filter_upwards [value_transition V a e f z hz hdz, hτz.continuousAt.tendsto.eventually hfb, hre']
      with w hw hfd hrew
    change value e V a w = value f V a (τ w) at hw
    change value f V a (τ w) = (∏ b, τ w (coord d b) ^ l b) * v (τ w) at hfd
    change τ w (coord d j) = w (coord c i) * r w at hrew
    rw [hw,hfd]
    have hprod := Finset.mul_prod_erase Finset.univ (fun b : Fin d.branches => τ w (coord d b) ^ l b)
      (Finset.mem_univ j)
    rw [← hprod,hrew,mul_pow]
    simp only [q,mul_assoc]
  exact power_exp_unique (coord c i) hreg.1 _ _ p q hp hq hpn hqn (hp'.symm.trans hq')

end CodexAIGC.DivisorialOrderInChart

#print axioms CodexAIGC.DivisorialOrderInChart.same_chart
#print axioms CodexAIGC.DivisorialOrderInChart.across_charts
end CodexAIGCDivisorialOrderInChartProof

section CodexAIGCDivisorialBranchOrderProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.DivisorialBranchOrder

open DivisorialOrderInChart

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev OnComponent (V : Opens X.space) (i : Fin D.count) :=
  {x : X.space // x ∈ V ∧ x ∈ D.component i}

def order (V : Opens X.space) (m : divisorialSubmonoid D V)
    (i : Fin D.count) (x : OnComponent D V i) : ℕ :=
  let c := Classical.choice (D.adapted x.val)
  let j := Classical.choose ((c.component_equation i x.val c.contains).mp x.property.2)
  let k := Classical.choose (factor m.val m.property x.property.1 c)
  k j

theorem order_eq {V : Opens X.space} (m : divisorialSubmonoid D V)
    {i : Fin D.count} (x : OnComponent D V i) (c : AdaptedChart D.component x.val)
    (j : Fin c.branches) (hj : c.label j = i)
    {k : Fin c.branches → ℕ} {u : Coordinates X → ℂ}
    (hf : GermFactor V m.val c k u) : order D V m i x = k j := by
  let e := Classical.choice (D.adapted x.val)
  let he := (e.component_equation i x.val e.contains).mp x.property.2
  let g := factor m.val m.property x.property.1 e
  exact across_charts x.property.1 e c
    (Classical.choose_spec (Classical.choose_spec g)) hf (Classical.choose he) j
    ((Classical.choose_spec he).1.trans hj.symm) (Classical.choose_spec he).2

private theorem value_product {V : Opens X.space} (a b : HolomorphicFunction X V)
    (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X V e) :
    value e V (a * b) =ᶠ[𝓝 z] (fun w => value e V a w * value e V b w) := by
  filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz]
    with w hw
  rw [value_from_coordinates e V (a * b) w hw, value_from_coordinates e V a w hw,
    value_from_coordinates e V b w hw]
  rfl

private theorem product_factor {V : Opens X.space} {a b : HolomorphicFunction X V}
    {x : X.space} (hx : x ∈ V) (c : AdaptedChart D.component x)
    {k l : Fin c.branches → ℕ} {u v : Coordinates X → ℂ}
    (hk : GermFactor V a c k u) (hl : GermFactor V b c l v) :
    GermFactor V (a * b) c (k + l) (fun z => u z * v z) := by
  refine ⟨hk.1.mul hl.1, mul_ne_zero hk.2.1 hl.2.1, ?_⟩
  have hz := coordinate_mem c.chart V ⟨x,hx⟩ c.contains
  have hV := value_product a b c.chart (c.chart.val x) hz
  filter_upwards [hV, hk.2.2, hl.2.2] with w hw ha hb
  calc
    _ = ((∏ i, w (coord c i) ^ k i) * u w) * ((∏ i, w (coord c i) ^ l i) * v w) := by rw [hw,ha,hb]
    _ = ((∏ i, w (coord c i) ^ k i) * (∏ i, w (coord c i) ^ l i)) * (u w * v w) := by ring
    _ = (∏ i, w (coord c i) ^ (k + l) i) * (u w * v w) := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem order_mul {V : Opens X.space} (a b : divisorialSubmonoid D V)
    {i : Fin D.count} (x : OnComponent D V i) :
    order D V (a*b) i x = order D V a i x + order D V b i x := by
  let c := Classical.choice (D.adapted x.val)
  obtain ⟨j,hj,_⟩ := (c.component_equation i x.val c.contains).mp x.property.2
  obtain ⟨k,u,hk⟩ := factor a.val a.property x.property.1 c
  obtain ⟨l,v,hl⟩ := factor b.val b.property x.property.1 c
  have hm : GermFactor V (a*b).val c (k+l) (fun z => u z * v z) :=
    product_factor D x.property.1 c hk hl
  rw [order_eq D (a*b) x c j hj hm, order_eq D a x c j hj hk, order_eq D b x c j hj hl]
  rfl

theorem order_zero_of_ne_zero {V : Opens X.space} (m : divisorialSubmonoid D V)
    {i : Fin D.count} (x : OnComponent D V i) (h : m.val.val ⟨x.val,x.property.1⟩ ≠ 0) :
    order D V m i x = 0 := by
  let c := Classical.choice (D.adapted x.val)
  obtain ⟨j,hj,_⟩ := (c.component_equation i x.val c.contains).mp x.property.2
  let u := value c.chart V m.val
  have hu : u (c.chart.val x.val) ≠ 0 := by
    dsimp only [u]
    rw [value_at c.chart V m.val ⟨x.val,x.property.1⟩ c.contains]
    exact h
  have hf : GermFactor V m.val c (fun _ => 0) u := by
    refine ⟨value_analytic c.chart V m.val _ (coordinate_mem c.chart V ⟨x.val,x.property.1⟩ c.contains),
      hu, Eventually.of_forall (fun z => ?_)⟩
    simp [u]
  exact order_eq D m x c j hj hf

theorem order_restrict {V W : Opens X.space} (h : W ≤ V) (m : divisorialSubmonoid D V)
    {i : Fin D.count} (x : OnComponent D W i) :
    order D W (DivisorialOrderRestriction.monoidMap D h m) i x =
      order D V m i ⟨x.val, h x.property.1, x.property.2⟩ := by
  let c := Classical.choice (D.adapted x.val)
  obtain ⟨j,hj,_⟩ := (c.component_equation i x.val c.contains).mp x.property.2
  obtain ⟨k,u,hk⟩ := factor m.val m.property (h x.property.1) c
  let n := DivisorialOrderRestriction.monoidMap D h m
  have he : value c.chart W n.val =ᶠ[𝓝 (c.chart.val x.val)] value c.chart V m.val := by
    filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds
      (coordinate_mem c.chart W ⟨x.val,x.property.1⟩ c.contains)] with w hw
    have hV : w ∈ chartDomain X V c.chart := ⟨hw.1,interior_mono h hw.2⟩
    rw [value_from_coordinates c.chart W n.val w hw, value_from_coordinates c.chart V m.val w hV]
    rfl
  have hk' : GermFactor W n.val c k u := ⟨hk.1,hk.2.1,he.trans hk.2.2⟩
  exact (order_eq D n x c j hj hk').trans
    (order_eq D m ⟨x.val, h x.property.1, x.property.2⟩ c j hj hk).symm

private def rebase {x y : X.space} (c : AdaptedChart D.component x) (hy : y ∈ c.chart.val.source) :
    AdaptedChart D.component y where
  chart := c.chart
  contains := hy
  branches := c.branches
  branches_le := c.branches_le
  label := c.label
  component_equation := c.component_equation

set_option maxHeartbeats 350000 in
theorem locallyConstant {V : Opens X.space} (m : divisorialSubmonoid D V) (i : Fin D.count) :
    IsLocallyConstant (order D V m i) := by
  classical
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let c := Classical.choice (D.adapted x.val)
  obtain ⟨j,hj,_⟩ := (c.component_equation i x.val c.contains).mp x.property.2
  obtain ⟨k,u,hk⟩ := factor m.val m.property x.property.1 c
  have he : value c.chart V m.val =ᶠ[𝓝 (c.chart.val x.val)]
      (fun z => (∏ b, z (coord c b) ^ k b) * u z) := hk.2.2
  have hP : ∀ᶠ y in 𝓝 x.val, y ∈ c.chart.val.source ∧
      AnalyticAt ℂ u (c.chart.val y) ∧ u (c.chart.val y) ≠ 0 ∧
      value c.chart V m.val =ᶠ[𝓝 (c.chart.val y)] (fun z => (∏ b, z (coord c b) ^ k b) * u z) := by
    have ht := (c.chart.val.continuousAt c.contains).tendsto
    filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
      ht.eventually (hk.1.eventually_analyticAt.and
        ((hk.1.continuousAt.eventually_ne hk.2.1).and he.eventuallyEq_nhds))] with y hy hh
    exact ⟨hy,hh⟩
  obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp hP
  refine ⟨Subtype.val ⁻¹' U, ho.preimage continuous_subtype_val, hx, ?_⟩
  intro y hy
  let d := rebase D c (hU y.val hy).1
  have hd : GermFactor V m.val d k u := (hU y.val hy).2
  exact (order_eq D m y d j hj hd).trans (order_eq D m x c j hj hk).symm

end CodexAIGC.DivisorialBranchOrder

#print axioms CodexAIGC.DivisorialBranchOrder.order_mul
#print axioms CodexAIGC.DivisorialBranchOrder.order_zero_of_ne_zero
#print axioms CodexAIGC.DivisorialBranchOrder.order_restrict
#print axioms CodexAIGC.DivisorialBranchOrder.locallyConstant
end CodexAIGCDivisorialBranchOrderProof

section CodexAIGCLocallyConstantIntegerSheafProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.LocallyConstantIntegerSheaf

private def restrict {T : TopCat.{0}} {U V : Opens T} (h : V ≤ U) :
    LocallyConstant U ℤ →ₗ[ℤ] LocallyConstant V ℤ where
  toFun f := f.comap ⟨fun y => ⟨y.val, h y.property⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩
  map_add' _ _ := LocallyConstant.ext fun _ => rfl
  map_smul' _ _ := LocallyConstant.ext fun _ => rfl

def presheaf (T : TopCat.{0}) : TopCat.Presheaf (ModuleCat ℤ) T where
  obj U := ModuleCat.of ℤ (LocallyConstant U.unop ℤ)
  map f := ModuleCat.ofHom (restrict (leOfHom f.unop))
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact LocallyConstant.ext fun _ => rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact LocallyConstant.ext fun _ => rfl

private theorem isSheaf (T : TopCat.{0}) : (presheaf T).IsSheaf := by
  letI : TopologicalSpace ℤ := ⊥
  letI : DiscreteTopology ℤ := ⟨rfl⟩
  let G := TopCat.sheafToTop (X := T) (TopCat.of ℤ)
  let eqv (U : (Opens T)ᵒᵖ) :
      ((Opens.toTopCat T).obj U.unop ⟶ TopCat.of ℤ) ≃ LocallyConstant U.unop ℤ :=
    { toFun := fun f => ⟨f, (IsLocallyConstant.iff_continuous f).mpr f.hom.continuous⟩
      invFun := fun f => TopCat.ofHom ⟨f, f.isLocallyConstant.continuous⟩
      left_inv := fun _ => TopCat.hom_ext (ContinuousMap.ext (fun _ => rfl))
      right_inv := fun _ => LocallyConstant.ext fun _ => rfl }
  have e : G.obj ≅ (presheaf T) ⋙ forget (ModuleCat ℤ) :=
    NatIso.ofComponents (fun U => by exact (eqv U).toIso) (by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro f
      exact LocallyConstant.ext fun _ => rfl)
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat ℤ)) (presheaf T)).mpr
  exact TopCat.Presheaf.isSheaf_of_iso e G.property

def sheaf (T : TopCat.{0}) : ModuleSheaf ℤ T := ⟨presheaf T, isSheaf T⟩

def constMap (T : TopCat.{0}) :
    ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of ℤ ℤ)) ⟶ presheaf T where
  app U := ModuleCat.ofHom {
    toFun := LocallyConstant.const U.unop
    map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
    map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact LocallyConstant.ext fun _ => rfl

private instance locallyInjective (T : TopCat.{0}) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) (constMap T) where
  equalizerSieve_mem {U} a b h := by
    intro x hx
    have hab : a = b := congrArg (fun f : LocallyConstant U.unop ℤ => f ⟨x,hx⟩) h
    refine ⟨U.unop, 𝟙 U.unop, ?_, hx⟩
    change a = b
    exact hab

private instance locallySurjective (T : TopCat.{0}) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) (constMap T) where
  imageSieve_mem {U} s := by
    let f : LocallyConstant U ℤ := s
    intro x hx
    let V : Opens T := ⟨Subtype.val '' {y : U | f y = f ⟨x,hx⟩},
      U.isOpen.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber _)⟩
    have hVU : V ≤ U := by
      rintro y ⟨z,_,rfl⟩
      exact z.property
    refine ⟨V, homOfLE hVU, ⟨f ⟨x,hx⟩, ?_⟩, ⟨⟨x,hx⟩, rfl, rfl⟩⟩
    apply LocallyConstant.ext
    intro y
    obtain ⟨z,hz,hzy⟩ := y.property
    change f ⟨x,hx⟩ = f ⟨y.val,hVU y.property⟩
    have h : (⟨y.val,hVU y.property⟩ : U) = z := Subtype.ext hzy.symm
    rw [h]
    exact hz.symm

def constantIso (T : TopCat.{0}) : constantSheaf ℤ T ≅ sheaf T := by
  let J := Opens.grothendieckTopology T
  letI : IsIso ((presheafToSheaf J (ModuleCat ℤ)).map (constMap T)) :=
    (J.W_iff _).mp (J.W_of_isLocallyBijective (constMap T))
  exact asIso ((presheafToSheaf J (ModuleCat ℤ)).map (constMap T)) ≪≫
    asIso ((sheafificationAdjunction J (ModuleCat ℤ)).counit.app (sheaf T))

end CodexAIGC.LocallyConstantIntegerSheaf

#print axioms CodexAIGC.LocallyConstantIntegerSheaf.constantIso
end CodexAIGCLocallyConstantIntegerSheafProof

section CodexAIGCSheafifiedOrderCokernelProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.SheafifiedOrderCokernel

variable {T : TopCat.{0}} {P Q S : TopCat.Presheaf (ModuleCat ℤ) T}

private theorem quotient_surjective (u : P ⟶ Q) (V : (Opens T)ᵒᵖ) :
    Function.Surjective ((cokernel.π u).app V) := by
  let F := (evaluation (Opens T)ᵒᵖ (ModuleCat ℤ)).obj V
  haveI : Epi (F.map (cokernel.π u)) := inferInstance
  exact (ModuleCat.epi_iff_surjective ((cokernel.π u).app V)).mp
    (show Epi (F.map (cokernel.π u)) from inferInstance)

set_option maxHeartbeats 350000 in
/-- If a section map has local lifts and its kernel is locally the image of
the preceding map, the induced cokernel map is an isomorphism after sheafification. -/
theorem isIso (u : P ⟶ Q) (f : Q ⟶ S) (hh : u ≫ f = 0)
    (surj : ∀ (V : Opens T) (s : S.obj (op V)) (x : T), x ∈ V →
      ∃ (W : Opens T) (h : W ≤ V), x ∈ W ∧
        ∃ a : Q.obj (op W), f.app (op W) a = S.map (homOfLE h).op s)
    (ker : ∀ (V : Opens T) (a : Q.obj (op V)), f.app (op V) a = 0 →
      ∀ x : T, x ∈ V → ∃ (W : Opens T) (h : W ≤ V), x ∈ W ∧
        ∃ b : P.obj (op W), Q.map (homOfLE h).op a = u.app (op W) b) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℤ)).map (cokernel.desc u f hh)) := by
  let J := Opens.grothendieckTopology T
  let g := cokernel.desc u f hh
  let q := cokernel.π u
  have hq : q ≫ g = f := cokernel.π_desc _ _ _
  have fac (V : (Opens T)ᵒᵖ) (a : Q.obj V) : g.app V (q.app V a) = f.app V a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hq V) a
  letI : Presheaf.IsLocallySurjective J g := ⟨by
    intro V s x hx
    obtain ⟨W,h,hxW,a,ha⟩ := surj V s x hx
    refine ⟨W,homOfLE h,⟨q.app (op W) a, ?_⟩,hxW⟩
    exact (fac _ _).trans ha⟩
  letI : Presheaf.IsLocallyInjective J g := ⟨by
    intro V a b hab x hx
    obtain ⟨c,rfl⟩ := quotient_surjective u V a
    obtain ⟨d,rfl⟩ := quotient_surjective u V b
    rw [fac,fac] at hab
    have hcd : f.app V (c-d) = 0 := (map_sub (f.app V).hom c d).trans (sub_eq_zero.mpr hab)
    obtain ⟨W,h,hxW,z,hz⟩ := ker V.unop (c-d) hcd x hx
    let j := homOfLE h
    refine ⟨W,j,?_ ,hxW⟩
    have hz' : q.app (op W) (Q.map j.op (c-d)) = 0 := by
      rw [show Q.map j.op (c-d) = _ from hz]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (cokernel.condition u) (op W)) z
    have hn := ConcreteCategory.congr_hom (q.naturality j.op) (c-d)
    change q.app (op W) (Q.map j.op (c-d)) = (cokernel u).map j.op (q.app V (c-d)) at hn
    have h := hn.symm.trans hz'
    change (cokernel u).map j.op (q.app V (c-d)) = 0 at h
    rw [show q.app V (c-d) = q.app V c - q.app V d from map_sub (q.app V).hom c d,
      show (cokernel u).map j.op (q.app V c - q.app V d) =
        (cokernel u).map j.op (q.app V c) - (cokernel u).map j.op (q.app V d) from
          map_sub ((cokernel u).map j.op).hom _ _] at h
    exact sub_eq_zero.mp h⟩
  exact (J.W_iff g).mp (J.W_of_isLocallyBijective g)

end CodexAIGC.SheafifiedOrderCokernel

#print axioms CodexAIGC.SheafifiedOrderCokernel.isIso
end CodexAIGCSheafifiedOrderCokernelProof

section CodexAIGCDivisorialOrderKernelProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.DivisorialOrderKernel

open DivisorialOrderInChart DivisorialBranchOrder

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {V : Opens X.space}

def EqualAt (a b : divisorialSubmonoid D V) (x : V) : Prop :=
  ∀ (i : Fin D.count) (hi : x.val ∈ D.component i),
    order D V a i ⟨x.val,x.property,hi⟩ = order D V b i ⟨x.val,x.property,hi⟩

set_option maxHeartbeats 370000 in
theorem normalized_factor (a : divisorialSubmonoid D V) (x : V) (c : AdaptedChart D.component x.val) :
    ∃ (k : Fin c.branches → ℕ) (u : Coordinates X → ℂ), GermFactor V a.val c k u ∧
      ∀ i, c.chart.val x.val (coord c i) ≠ 0 → k i = 0 := by
  classical
  obtain ⟨k,v,h⟩ := factor a.val a.property x.property c
  let z₀ := c.chart.val x.val
  let l (i : Fin c.branches) := if z₀ (coord c i) = 0 then k i else 0
  let n (i : Fin c.branches) := if z₀ (coord c i) = 0 then 0 else k i
  let b (w : Coordinates X) := ∏ i, w (coord c i) ^ n i
  let u (w : Coordinates X) := b w * v w
  have hba : AnalyticAt ℂ b z₀ :=
    Finset.univ.analyticAt_fun_prod (fun i _ =>
      ((ContinuousLinearMap.proj (coord c i) : Coordinates X →L[ℂ] ℂ).analyticAt _).pow _)
  have hbn : b z₀ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hz : z₀ (coord c i) = 0
    · simp [n,hz]
    · exact pow_ne_zero _ hz
  refine ⟨l,u,⟨hba.mul h.1,mul_ne_zero hbn h.2.1,?_⟩,fun i hi => if_neg hi⟩
  filter_upwards [h.2.2] with w hw
  have hw' : value c.chart V a.val w = (∏ i, w (coord c i) ^ k i) * v w := hw
  rw [hw']
  have hp : (∏ i, w (coord c i) ^ k i) = (∏ i, w (coord c i) ^ l i) * b w := by
    change _ = _ * (∏ i, w (coord c i) ^ n i)
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hz : z₀ (coord c i) = 0 <;> simp [l,n,hz]
  rw [hp,mul_assoc]

/-- Equal component orders give an analytic, nonvanishing ratio on a
neighborhood of the point, expressed in any chosen adapted chart. -/
theorem unit_germ (a b : divisorialSubmonoid D V) (x : V) (c : AdaptedChart D.component x.val)
    (h : EqualAt a b x) :
    ∃ r : Coordinates X → ℂ, AnalyticAt ℂ r (c.chart.val x.val) ∧ r (c.chart.val x.val) ≠ 0 ∧
      value c.chart V a.val =ᶠ[𝓝 (c.chart.val x.val)]
        (fun z => value c.chart V b.val z * r z) := by
  classical
  obtain ⟨k,u,hk,hkn⟩ := normalized_factor a x c
  obtain ⟨l,v,hl,hln⟩ := normalized_factor b x c
  have he : k = l := by
    funext i
    by_cases hi : c.chart.val x.val (coord c i) = 0
    · have hx : x.val ∈ D.component (c.label i) :=
        (c.component_equation _ x.val c.contains).mpr ⟨i,rfl,hi⟩
      let y : OnComponent D V (c.label i) := ⟨x.val,x.property,hx⟩
      exact (order_eq D a y c i rfl hk).symm.trans ((h _ hx).trans (order_eq D b y c i rfl hl))
    · exact (hkn i hi).trans (hln i hi).symm
  subst l
  refine ⟨fun z => u z * (v z)⁻¹, hk.1.mul (hl.1.inv hl.2.1),
    mul_ne_zero hk.2.1 (inv_ne_zero hl.2.1), ?_⟩
  filter_upwards [hk.2.2, hl.2.2, hl.1.continuousAt.eventually_ne hl.2.1] with w ha hb hnv
  rw [ha,hb]
  calc
    _ = ((∏ i, w (coord c i) ^ k i) * u w) * (v w * (v w)⁻¹) := by rw [mul_inv_cancel₀ hnv,mul_one]
    _ = _ := by ring

end CodexAIGC.DivisorialOrderKernel

#print axioms CodexAIGC.DivisorialOrderKernel.unit_germ
end CodexAIGCDivisorialOrderKernelProof

section CodexAIGCDivisorialNormalizationOrdersProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace Set
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.DivisorialNormalizationOrders

open DivisorialBranchOrder

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev normalization := (multipleIntersectionModel D 1).analytic.space

abbrev map : normalization D ⟶ X.space := (multipleIntersectionModel D 1).map

abbrev over (V : Opens X.space) : Opens (normalization D) := (Opens.map (map D)).obj V

private def indexLabel (I : IntersectionIndex D 1) : Fin D.count :=
  Classical.choose (Finset.card_eq_one.mp I.property)

private theorem indexLabel_mem (I : IntersectionIndex D 1) : indexLabel D I ∈ I.val := by
  have h : I.val = {indexLabel D I} := Classical.choose_spec (Finset.card_eq_one.mp I.property)
  rw [h]
  exact Finset.mem_singleton_self _

def label (y : normalization D) : Fin D.count :=
  indexLabel D ((multipleIntersectionModel D 1).underlying y).1

theorem label_member (y : normalization D) : map D y ∈ D.component (label D y) := by
  let z := (multipleIntersectionModel D 1).underlying y
  exact z.2.property _ (indexLabel_mem D z.1)

theorem isLocallyConstant_label : IsLocallyConstant (label D) := by
  have h : IsLocallyConstant (fun z : multipleIntersectionSpace D 1 => indexLabel D z.1) := by
    intro S
    change IsOpen ((fun z : Σ I : IntersectionIndex D 1, intersectionSpace D I.val =>
      indexLabel D z.1) ⁻¹' S)
    rw [isOpen_sigma_iff]
    intro i
    change IsOpen {z : intersectionSpace D i.val | indexLabel D i ∈ S}
    by_cases hi : indexLabel D i ∈ S <;> simp [hi]
  exact h.comp_continuous (multipleIntersectionModel D 1).underlying.continuous

/-- The point of the singleton component over a point of the ambient divisor. -/
theorem exists_over_component (V : Opens X.space) (i : Fin D.count) (x : OnComponent D V i) :
    ∃ y : over D V, map D y.val = x.val ∧ label D y.val = i := by
  classical
  let I : IntersectionIndex D 1 := ⟨{i}, Finset.card_singleton i⟩
  let s : intersectionSpace D I.val := ⟨x.val, by
    intro j hj
    have he : j = i := Finset.mem_singleton.mp hj
    exact he.symm ▸ x.property.2⟩
  let p : multipleIntersectionSpace D 1 := ⟨I,s⟩
  let e := (multipleIntersectionModel D 1).underlying
  let y := e.symm p
  have hy : e y = p := e.apply_symm_apply p
  have hmap : map D y = x.val := congrArg (multipleIntersectionMap D 1) hy
  have hlabel : label D y = i := by
    change indexLabel D (e y).1 = i
    rw [hy]
    exact Finset.mem_singleton.mp (indexLabel_mem D I)
  have hyV : y ∈ over D V := by
    change map D y ∈ V
    rw [hmap]
    exact x.property.1
  exact ⟨⟨y,hyV⟩, hmap, hlabel⟩

def basePoint (V : Opens X.space) (y : over D V) : OnComponent D V (label D y.val) :=
  ⟨map D y.val, y.property, label_member D y.val⟩

private theorem order_at_label {V : Opens X.space} (m : divisorialSubmonoid D V) (y : over D V)
    (i : Fin D.count) (h : label D y.val = i) :
    order D V m (label D y.val) (basePoint D V y) =
      order D V m i ⟨map D y.val, y.property, h ▸ label_member D y.val⟩ := by
  subst i
  rfl

set_option maxHeartbeats 420000 in
private theorem local_const_order (V : Opens X.space) (m : divisorialSubmonoid D V) :
    IsLocallyConstant (fun y : over D V => (order D V m (label D y.val) (basePoint D V y) : ℤ)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro y
  let i := label D y.val
  let x := basePoint D V y
  obtain ⟨U,ho,hx,he⟩ := (locallyConstant D m i).exists_open x
  obtain ⟨W,hW,hWW⟩ := isOpen_induced_iff.mp ho
  let b (p : over D V) := map D p.val
  have hb : Continuous b := (map D).hom.continuous.comp continuous_subtype_val
  let A : Set (over D V) := {p | label D p.val = i}
  have ha : IsOpen A := ((isLocallyConstant_label D).comp_continuous
    (continuous_subtype_val : Continuous (Subtype.val : over D V → normalization D))).isOpen_fiber i
  have hyW : b y ∈ W := by
    have h : x ∈ Subtype.val ⁻¹' W := hWW.symm ▸ hx
    exact h
  refine ⟨A ∩ b ⁻¹' W, ha.inter (hW.preimage hb), ⟨rfl,hyW⟩, ?_⟩
  intro z hz
  have hzlab : label D z.val = i := hz.1
  have hzD : b z ∈ D.component i := hzlab ▸ label_member D z.val
  let t : OnComponent D V i := ⟨b z,z.property,hzD⟩
  have ht : t ∈ U := by
    rw [← hWW]
    exact hz.2
  exact congrArg (fun n : ℕ => (n : ℤ))
    ((order_at_label D m z i hzlab).trans (he t ht))

def orderSection (V : Opens X.space) (m : divisorialSubmonoid D V) :
    LocallyConstant (over D V) ℤ :=
  ⟨_, local_const_order D V m⟩

theorem orderSection_mul {V : Opens X.space} (a b : divisorialSubmonoid D V) :
    orderSection D V (a*b) = orderSection D V a + orderSection D V b := by
  apply LocallyConstant.ext
  intro y
  change (order D V (a*b) (label D y.val) (basePoint D V y) : ℤ) =
    (order D V a (label D y.val) (basePoint D V y) : ℤ) +
    (order D V b (label D y.val) (basePoint D V y) : ℤ)
  rw [order_mul D a b, Nat.cast_add]

theorem orderSection_unit {V : Opens X.space} (m : divisorialSubmonoid D V)
    (hm : ∀ y : V, m.val.val y ≠ 0) : orderSection D V m = 0 := by
  apply LocallyConstant.ext
  intro y
  change (order D V m (label D y.val) (basePoint D V y) : ℤ) = 0
  rw [order_zero_of_ne_zero D m (basePoint D V y) (hm ⟨map D y.val,y.property⟩)]
  rfl

theorem orderSection_res {V W : Opens X.space} (h : W ≤ V) (m : divisorialSubmonoid D V)
    (y : over D W) :
    orderSection D W (DivisorialOrderRestriction.monoidMap D h m) y =
      orderSection D V m ⟨y.val,h y.property⟩ :=
  congrArg (fun n : ℕ => (n : ℤ)) (order_restrict D h m (basePoint D W y))

def monoidOrder (V : Opens X.space) : divisorialSubmonoid D V →* Multiplicative (LocallyConstant (over D V) ℤ) where
  toFun m := Multiplicative.ofAdd (orderSection D V m)
  map_one' := orderSection_unit D 1 (fun _ => one_ne_zero)
  map_mul' := orderSection_mul D

def completedOrder (V : Opens X.space) :
    DivisorialGroupRaw D V →ₗ[ℤ] LocallyConstant (over D V) ℤ :=
  (Algebra.GrothendieckGroup.lift (monoidOrder D V)).toAdditive.toIntLinearMap

theorem completedOrder_of (V : Opens X.space) (m : divisorialSubmonoid D V) :
    completedOrder D V (Additive.ofMul (Algebra.GrothendieckGroup.of m)) = orderSection D V m :=
  congrArg Multiplicative.toAdd (DFunLike.congr_fun
    (Algebra.GrothendieckGroup.lift.symm_apply_apply (monoidOrder D V)) m)

end CodexAIGC.DivisorialNormalizationOrders

#print axioms CodexAIGC.DivisorialNormalizationOrders.completedOrder
#print axioms CodexAIGC.DivisorialNormalizationOrders.orderSection_res
end CodexAIGCDivisorialNormalizationOrdersProof

section CodexAIGCDivisorialOrderLocalUnitsProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter Opposite TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.DivisorialOrderLocalUnits

open DivisorialOrderKernel DivisorialOrderRestriction

set_option maxHeartbeats 360000 in
/-- A quotient with equal component orders is a holomorphic unit locally, as a
section of the original unit sheaf embedded in the divisorial monoid. -/
theorem local_unit_ratio {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (a b : divisorialSubmonoid D V) (x : V) (h : EqualAt a b x) :
    ∃ (W : Opens X.space) (hWV : W ≤ V), x.val ∈ W ∧
      ∃ u : (HolomorphicFunction X W)ˣ,
        monoidMap D hWV a =
          monoidMap D hWV b * (show divisorialSubmonoid D W from
            ((divisorialUnitsInclusion D).hom.app (op W)) u) := by
  classical
  let c := Classical.choice (D.adapted x.val)
  let e := c.chart
  obtain ⟨r,hr,hrn,he⟩ := unit_germ a b x c h
  have hlocal : ∀ᶠ y in 𝓝 x.val, y ∈ V ∧ y ∈ e.val.source ∧ AnalyticAt ℂ r (e.val y) ∧
      r (e.val y) ≠ 0 ∧ value e V a.val (e.val y) = value e V b.val (e.val y) * r (e.val y) := by
    have ht := (e.val.continuousAt c.contains).tendsto
    filter_upwards [V.isOpen.mem_nhds x.property, e.val.open_source.mem_nhds c.contains,
      ht.eventually (hr.eventually_analyticAt.and ((hr.continuousAt.eventually_ne hrn).and he))]
      with y hyv hye h
    exact ⟨hyv,hye,h⟩
  obtain ⟨O,hO,ho,hx⟩ := eventually_nhds_iff.mp hlocal
  let W : Opens X.space := ⟨O,ho⟩
  have hWV : W ≤ V := fun y hy => (hO y hy).1
  have hC : (W : Set X.space) ⊆ e.val.source := fun y hy => (hO y hy).2.1
  have hA (z : Coordinates X) (hz : z ∈ chartDomain X W e) : AnalyticAt ℂ r z ∧ r z ≠ 0 := by
    have hr := (hO (e.val.symm z) (interior_subset hz.2)).2.2
    rw [e.val.right_inv hz.1] at hr
    exact ⟨hr.1,hr.2.1⟩
  let u := fromCoordinates e W hC r (fun z hz => (hA z hz).1)
  let v := fromCoordinates e W hC (fun z => (r z)⁻¹) (fun z hz => (hA z hz).1.inv (hA z hz).2)
  have hu (y : W) : u.val y = r (e.val y.val) := fromCoordinates_at e W hC _ _ y
  have hv (y : W) : v.val y = (r (e.val y.val))⁻¹ := fromCoordinates_at e W hC _ _ y
  let f : (HolomorphicFunction X W)ˣ := ⟨u,v,
    by
      apply Subtype.ext
      funext y
      change u.val y * v.val y = (1 : ℂ)
      rw [hu,hv,mul_inv_cancel₀ (hO y.val y.property).2.2.2.1],
    by
      apply Subtype.ext
      funext y
      change v.val y * u.val y = (1 : ℂ)
      rw [hu,hv,inv_mul_cancel₀ (hO y.val y.property).2.2.2.1]⟩
  refine ⟨W,hWV,hx,f,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext y
  let z : V := ⟨y.val,hWV y.property⟩
  change a.val.val z = b.val.val z * u.val y
  have hf := (hO y.val y.property).2.2.2.2
  rw [value_at e V a.val z (hC y.property), value_at e V b.val z (hC y.property)] at hf
  rw [hu]
  exact hf

end CodexAIGC.DivisorialOrderLocalUnits

#print axioms CodexAIGC.DivisorialOrderLocalUnits.local_unit_ratio
end CodexAIGCDivisorialOrderLocalUnitsProof

section CodexAIGCDivisorialOrderMorphismProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.DivisorialOrderMorphism

open DivisorialNormalizationOrders
open Algebra.GrothendieckGroup

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

def orderSheaf : ModuleSheaf ℤ X.space :=
  (TopCat.Sheaf.pushforward (ModuleCat ℤ) (map D)).obj
    (LocallyConstantIntegerSheaf.sheaf (normalization D))

private def restriction {V W : Opens X.space} (h : W ≤ V) :
    LocallyConstant (over D V) ℤ →ₗ[ℤ] LocallyConstant (over D W) ℤ :=
  ((orderSheaf D).obj.map (homOfLE h).op).hom

theorem restriction_apply {V W : Opens X.space} (h : W ≤ V)
    (s : LocallyConstant (over D V) ℤ) (y : over D W) :
    restriction D h s y = s ⟨y.val,h y.property⟩ := rfl

private theorem group_ext {M A : Type} [CommMonoid M] [AddCommGroup A]
    (u v : Additive (Algebra.GrothendieckGroup M) →ₗ[ℤ] A)
    (h : ∀ a : M, u (Additive.ofMul (of a)) = v (Additive.ofMul (of a))) : u = v := by
  have he : u.toAddMonoidHom.toMultiplicative = v.toAddMonoidHom.toMultiplicative := by
    apply (lift (M := M) (G := Multiplicative A)).symm.injective
    apply MonoidHom.ext
    intro a
    exact congrArg Multiplicative.ofAdd (h a)
  apply LinearMap.ext
  intro a
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he (Additive.toMul a))

def presheafOrder : groupCompletionPresheaf (divisorialMonoidSheaf D) ⟶ (orderSheaf D).obj where
  app V := ModuleCat.ofHom (completedOrder D V.unop)
  naturality := by
    intro U V f
    let h : V.unop ≤ U.unop := leOfHom f.unop
    have hf : f = (homOfLE h).op := Subsingleton.elim _ _
    rw [hf]
    let R := restriction D h
    apply ModuleCat.hom_ext
    change (completedOrder D V.unop).comp (DivisorialOrderRestriction.groupMap D h) =
      R.comp (completedOrder D U.unop)
    apply group_ext
    intro m
    change completedOrder D V.unop (DivisorialOrderRestriction.groupMap D h (Additive.ofMul (of m))) =
      R (completedOrder D U.unop (Additive.ofMul (of m)))
    rw [DivisorialOrderRestriction.groupMap_of D h, completedOrder_of D, completedOrder_of D]
    apply LocallyConstant.ext
    intro y
    change orderSection D V.unop (DivisorialOrderRestriction.monoidMap D h m) y =
      restriction D h (orderSection D U.unop m) y
    rw [restriction_apply D h]
    exact orderSection_res D h m y

private abbrev unitsMap :=
  Functor.whiskerRight (divisorialUnitsInclusion D).hom monoidGroupCompletionFunctor

theorem presheaf_units_zero : unitsMap D ≫ presheafOrder D = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply group_ext
  intro m
  let I := (divisorialUnitsInclusion D).hom.app V
  let φ := (of : divisorialSubmonoid D V.unop →*
      Algebra.GrothendieckGroup (divisorialSubmonoid D V.unop)).comp I.hom
  have hφ : lift φ (of m) = φ m := DFunLike.congr_fun (lift.symm_apply_apply φ) m
  change completedOrder D V.unop (Additive.ofMul (lift φ (of m))) = 0
  rw [hφ]
  change completedOrder D V.unop (Additive.ofMul (of (I m))) = 0
  rw [completedOrder_of]
  apply orderSection_unit D
  intro y hy
  have h := congrArg (fun f : HolomorphicFunction X V.unop => f.val y) m.val_inv
  change m.val.val y * m.inv.val y = (1 : ℂ) at h
  change m.val.val y = 0 at hy
  rw [hy,zero_mul] at h
  exact zero_ne_one h

def groupOrder : groupCompletionSheaf (divisorialMonoidSheaf D) ⟶ orderSheaf D :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℤ)).map (presheafOrder D) ≫
    (sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℤ)).counit.app (orderSheaf D)

theorem group_units_zero : groupCompletionMap (divisorialUnitsInclusion D) ≫ groupOrder D = 0 := by
  let J := Opens.grothendieckTopology X.space
  let F := presheafToSheaf J (ModuleCat ℤ)
  let c := (sheafificationAdjunction J (ModuleCat ℤ)).counit.app (orderSheaf D)
  change F.map (unitsMap D) ≫ F.map (presheafOrder D) ≫ c = 0
  rw [← Category.assoc, ← Functor.map_comp, presheaf_units_zero D, Functor.map_zero, zero_comp]

def characteristicOrder : divisorialCharacteristic D ⟶
    (TopCat.Sheaf.pushforward (ModuleCat ℤ) (multipleIntersectionModel D 1).map).obj
      (constantSheaf ℤ (multipleIntersectionModel D 1).analytic.space) :=
  cokernel.desc (groupCompletionMap (divisorialUnitsInclusion D)) (groupOrder D) (group_units_zero D) ≫
    ((TopCat.Sheaf.pushforward (ModuleCat ℤ) (map D)).mapIso
      (LocallyConstantIntegerSheaf.constantIso (normalization D))).inv

end CodexAIGC.DivisorialOrderMorphism

#print axioms CodexAIGC.DivisorialOrderMorphism.characteristicOrder
end CodexAIGCDivisorialOrderMorphismProof

section CodexAIGCDivisorialLocalOrderKernelProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.DivisorialLocalOrderKernel

open DivisorialBranchOrder DivisorialNormalizationOrders DivisorialOrderRestriction
  DivisorialOrderKernel DivisorialOrderLocalUnits DivisorialOrderMorphism
open Algebra.GrothendieckGroup

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem equalAt_of_eq_sections (V : Opens X.space) (a b : divisorialSubmonoid D V)
    (h : orderSection D V a = orderSection D V b) (x : V) : EqualAt a b x := by
  intro i hi
  let t : OnComponent D V i := ⟨x.val,x.property,hi⟩
  obtain ⟨y,hy,hl⟩ := exists_over_component D V i t
  have ev := congrArg (fun f : LocallyConstant (over D V) ℤ => f y) h
  have at_label (m : divisorialSubmonoid D V) (j : Fin D.count) (he : label D y.val = j) :
      orderSection D V m y =
        (order D V m j ⟨map D y.val,y.property,he ▸ label_member D y.val⟩ : ℤ) := by
    subst j
    rfl
  have hpt : (⟨map D y.val,y.property,hl ▸ label_member D y.val⟩ : OnComponent D V i) = t :=
    Subtype.ext hy
  rw [at_label a i hl,at_label b i hl,hpt] at ev
  exact_mod_cast ev

private theorem generator_difference (V : Opens X.space) (g : DivisorialGroupRaw D V) :
    ∃ a b : divisorialSubmonoid D V, g = Additive.ofMul (of a) - Additive.ofMul (of b) := by
  let S : Submonoid (divisorialSubmonoid D V) := ⊤
  obtain ⟨⟨a,b⟩,he⟩ := (Localization.monoidOf S).surj (Additive.toMul g)
  refine ⟨a,b.val,eq_sub_iff_add_eq.mpr ?_⟩
  change Additive.toMul g * of b.val = of a at he
  exact congrArg Additive.ofMul he

abbrev unitCompletionMap :=
  Functor.whiskerRight (divisorialUnitsInclusion D).hom monoidGroupCompletionFunctor

set_option maxHeartbeats 380000 in
theorem local_kernel (V : Opens X.space) (g : DivisorialGroupRaw D V)
    (hg : completedOrder D V g = 0) (x : X.space) (hx : x ∈ V) :
    ∃ (W : Opens X.space) (h : W ≤ V), x ∈ W ∧
      ∃ u : (groupCompletionPresheaf (ringUnitsSheaf (holomorphicRingSheaf X))).obj (op W),
        groupMap D h g = (unitCompletionMap D).app (op W) u := by
  obtain ⟨a,b,he⟩ := generator_difference D V g
  have h : orderSection D V a = orderSection D V b := by
    apply sub_eq_zero.mp
    rw [← completedOrder_of D V a, ← completedOrder_of D V b, ← map_sub, ← he]
    exact hg
  obtain ⟨W,hWV,hxW,u,hu⟩ :=
    local_unit_ratio D V a b ⟨x,hx⟩ (equalAt_of_eq_sections D V a b h ⟨x,hx⟩)
  let m := (divisorialUnitsInclusion D).hom.app (op W)
  let φ := (of : divisorialSubmonoid D W →* Algebra.GrothendieckGroup (divisorialSubmonoid D W)).comp m.hom
  refine ⟨W,hWV,hxW,Additive.ofMul (of u),?_⟩
  have hφ : lift φ (of u) = φ u := DFunLike.congr_fun (lift.symm_apply_apply φ) u
  change groupMap D hWV g = Additive.ofMul (lift φ (of u))
  let v : divisorialSubmonoid D W := m u
  have hv : monoidMap D hWV a = monoidMap D hWV b * v := hu
  rw [he, map_sub, groupMap_of D hWV,groupMap_of D hWV,hφ,hv]
  change Additive.ofMul (of (monoidMap D hWV b * v)) -
    Additive.ofMul (of (monoidMap D hWV b)) = Additive.ofMul (of v)
  rw [of.map_mul, ofMul_mul, add_comm, add_sub_cancel_right]

end CodexAIGC.DivisorialLocalOrderKernel

#print axioms CodexAIGC.DivisorialLocalOrderKernel.local_kernel
end CodexAIGCDivisorialLocalOrderKernelProof

section CodexAIGCNormalizationOrderLiftingProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Set
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.NormalizationOrderLifting

open DivisorialBranchOrder DivisorialNormalizationOrders

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def singletonIndex (i : Fin D.count) : IntersectionIndex D 1 :=
  ⟨{i}, Finset.card_singleton i⟩

private abbrev inclusion {V : Opens X.space} (i : Fin D.count) (x : OnComponent D V i) :
    intersectionSpace D (singletonIndex D i).val :=
  ⟨x.val, fun j hj => (Finset.mem_singleton.mp hj).symm ▸ x.property.2⟩

def liftComponent (V : Opens X.space) (i : Fin D.count) (x : OnComponent D V i) :
    over D V := by
  let e := (multipleIntersectionModel D 1).underlying
  let y := e.symm ⟨singletonIndex D i,inclusion D i x⟩
  have hp : map D y = x.val := by
    change multipleIntersectionMap D 1 (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨y, ?_⟩
  change map D y ∈ V
  rw [hp]
  exact x.property.1

theorem map_lift (V : Opens X.space) (i : Fin D.count) (x : OnComponent D V i) :
    map D (liftComponent D V i x).val = x.val := by
  change multipleIntersectionMap D 1
    ((multipleIntersectionModel D 1).underlying ((multipleIntersectionModel D 1).underlying.symm _)) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem label_lift (V : Opens X.space) (i : Fin D.count) (x : OnComponent D V i) :
    label D (liftComponent D V i x).val = i := by
  unfold label
  let e := (multipleIntersectionModel D 1).underlying
  let p : multipleIntersectionSpace D 1 := ⟨singletonIndex D i,inclusion D i x⟩
  change Classical.choose (Finset.card_eq_one.mp (e (e.symm p)).1.property) = i
  rw [e.apply_symm_apply]
  have he : ({i} : Finset (Fin D.count)) = {Classical.choose (Finset.card_eq_one.mp p.1.property)} :=
    Classical.choose_spec (Finset.card_eq_one.mp p.1.property)
  exact (Finset.singleton_inj.mp he).symm

theorem continuous_lift (V : Opens X.space) (i : Fin D.count) :
    Continuous (liftComponent D V i) := by
  apply Continuous.subtype_mk
  exact (multipleIntersectionModel D 1).underlying.symm.continuous.comp
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))

private theorem sigma_ext (p q : multipleIntersectionSpace D 1) (h : p.1 = q.1)
    (he : p.2.val = q.2.val) : p = q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  change i = j at h
  subst j
  change a.val = b.val at he
  rw [show a = b from Subtype.ext he]

theorem unique_over (V : Opens X.space) (y : over D V) (i : Fin D.count)
    (hl : label D y.val = i) :
    y = liftComponent D V i ⟨map D y.val,y.property,hl ▸ label_member D y.val⟩ := by
  apply Subtype.ext
  let e := (multipleIntersectionModel D 1).underlying
  let p : multipleIntersectionSpace D 1 := ⟨singletonIndex D i,
    inclusion D i ⟨map D y.val,y.property,hl ▸ label_member D y.val⟩⟩
  apply e.injective
  change e y.val = e (e.symm p)
  rw [e.apply_symm_apply]
  refine sigma_ext D (e y.val) p ?_ rfl
  apply Subtype.ext
  change (e y.val).1.val = {i}
  change Classical.choose (Finset.card_eq_one.mp (e y.val).1.property) = i at hl
  rw [← hl]
  exact Classical.choose_spec (Finset.card_eq_one.mp (e y.val).1.property)

def values {V : Opens X.space} (s : LocallyConstant (over D V) ℤ) (x : V) (i : Fin D.count) : ℤ := by
  classical
  exact if h : x.val ∈ D.component i then s (liftComponent D V i ⟨x.val,x.property,h⟩) else 0

set_option maxHeartbeats 430000 in
theorem uniform_neighborhood {V : Opens X.space} (s : LocallyConstant (over D V) ℤ)
    (x : V) (A : Opens X.space) (hx : x.val ∈ A) :
    ∃ (W : Opens X.space) (h : W ≤ V), x.val ∈ W ∧ W ≤ A ∧
      ∀ y : over D W, s ⟨y.val,h y.property⟩ = values D s x (label D y.val) := by
  classical
  have hU (i : Fin D.count) : ∃ U : Set X.space, IsOpen U ∧ x.val ∈ U ∧
      ∀ z : OnComponent D V i, z.val ∈ U →
        s (liftComponent D V i z) = values D s x i := by
    by_cases hi : x.val ∈ D.component i
    · let f := fun z : OnComponent D V i => s (liftComponent D V i z)
      have hf : IsLocallyConstant f := s.isLocallyConstant.comp_continuous (continuous_lift D V i)
      let q : OnComponent D V i := ⟨x.val,x.property,hi⟩
      have hO : IsOpen (f ⁻¹' {f q}) := hf.isOpen_fiber (f q)
      obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp hO
      have hq : q ∈ Subtype.val ⁻¹' U := he.symm ▸ Set.mem_singleton (f q)
      refine ⟨U,ho,hq,fun z hz => ?_⟩
      have hz' : z ∈ f ⁻¹' {f q} := he ▸ hz
      change f z = f q at hz'
      simpa only [values, dif_pos hi] using hz'
    · exact ⟨(D.component i)ᶜ, (D.component_closed i).isOpen_compl, hi,
        fun z hz => (hz z.property.2).elim⟩
  choose U ho hcenter hval using hU
  let W : Opens X.space := ⟨(V : Set X.space) ∩ (A : Set X.space) ∩ (⋂ i, U i),
    (V.isOpen.inter A.isOpen).inter (isOpen_iInter_of_finite ho)⟩
  have h : W ≤ V := fun _ hw => hw.1.1
  refine ⟨W,h,⟨⟨x.property,hx⟩, Set.mem_iInter.mpr hcenter⟩,fun _ hw => hw.1.2, ?_⟩
  intro y
  let z : over D V := ⟨y.val,h y.property⟩
  let i := label D y.val
  have hv : map D z.val ∈ U i := Set.mem_iInter.mp y.property.2 i
  exact (congrArg s (unique_over D V z i rfl)).trans
    (hval i ⟨map D z.val,z.property,label_member D z.val⟩ hv)

end CodexAIGC.NormalizationOrderLifting

#print axioms CodexAIGC.NormalizationOrderLifting.uniform_neighborhood
end CodexAIGCNormalizationOrderLiftingProof

section CodexAIGCDivisorialCoordinateOrdersProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.DivisorialCoordinateOrders

open DivisorialBranchOrder DivisorialOrderInChart

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)
  (W : Opens X.space) (hW : (W : Set X.space) ⊆ c.chart.val.source)

private def coordinate (i : Fin c.branches) : HolomorphicFunction X W :=
  fromCoordinates c.chart W hW (fun w => w (coord c i)) (fun z _ =>
    (ContinuousLinearMap.proj (coord c i) : Coordinates X →L[ℂ] ℂ).analyticAt z)

def branch (i : Fin c.branches) : divisorialSubmonoid D W :=
  ⟨coordinate c W hW i, by
    intro y hy
    change (coordinate c W hW i).val y ≠ 0
    rw [coordinate, fromCoordinates_at]
    exact Finset.prod_ne_zero_iff.mp (MeromorphicFractions.equation_ne_zero D c (hW y.property) hy)
      i (Finset.mem_univ i)⟩

private def rebase (y : W) : AdaptedChart D.component y.val where
  chart := c.chart
  contains := hW y.property
  branches := c.branches
  branches_le := c.branches_le
  label := c.label
  component_equation := c.component_equation

private theorem exponent (i : Fin c.branches) (y : W) :
    GermFactor W (branch c W hW i).val (rebase c W hW y)
      (fun j => if j = i then 1 else 0) (fun _ => 1) := by
  classical
  refine ⟨analyticAt_const, one_ne_zero, ?_⟩
  let z := c.chart.val y.val
  have hz : z ∈ chartDomain X W c.chart := coordinate_mem c.chart W y (hW y.property)
  change value c.chart W (coordinate c W hW i) =ᶠ[𝓝 z] (fun w =>
    (∏ j : Fin c.branches, w (coord c j) ^ (if j = i then 1 else 0 : ℕ)) * 1)
  filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
  rw [value_from_coordinates c.chart W _ w hw]
  have hcoord : (coordinate c W hW i).val ⟨c.chart.val.symm w,interior_subset hw.2⟩ =
      w (coord c i) := by
    rw [coordinate, fromCoordinates_at, c.chart.val.right_inv hw.1]
  rw [hcoord, mul_one, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem order_branch (i j : Fin c.branches) (y : OnComponent D W (c.label j)) :
    order D W (branch c W hW i) (c.label j) y = if j = i then 1 else 0 :=
  order_eq D (branch c W hW i) y (rebase c W hW ⟨y.val,y.property.1⟩) j rfl
    (exponent c W hW i ⟨y.val,y.property.1⟩)

private def orderHom (j : Fin c.branches) (y : OnComponent D W (c.label j)) :
    divisorialSubmonoid D W →* Multiplicative ℕ where
  toFun a := Multiplicative.ofAdd (order D W a (c.label j) y)
  map_one' := order_zero_of_ne_zero D 1 y one_ne_zero
  map_mul' a b := order_mul D a b y

theorem order_product (k : Fin c.branches → ℕ) (j : Fin c.branches)
    (y : OnComponent D W (c.label j)) :
    order D W (∏ i, branch c W hW i ^ k i) (c.label j) y = k j := by
  classical
  let f := orderHom c W j y
  have hf := congrArg Multiplicative.toAdd (map_prod f (fun i => branch c W hW i ^ k i) Finset.univ)
  change order D W (∏ i, branch c W hW i ^ k i) (c.label j) y =
    Multiplicative.toAdd (∏ i, f (branch c W hW i ^ k i)) at hf
  rw [hf]
  have hi (i : Fin c.branches) :
      f (branch c W hW i ^ k i) = (Multiplicative.ofAdd (if j = i then 1 else 0 : ℕ)) ^ k i := by
    rw [map_pow]
    congr 1
    exact order_branch c W hW i j y
  simp only [hi]
  rw [Finset.prod_eq_single j]
  · change k j • (if j = j then 1 else 0 : ℕ) = k j
    simp
  · intro i _ h
    simp [Ne.symm h, show (Multiplicative.ofAdd (0 : ℕ)) = 1 from rfl]
  · simp

end CodexAIGC.DivisorialCoordinateOrders

#print axioms CodexAIGC.DivisorialCoordinateOrders.order_product
end CodexAIGCDivisorialCoordinateOrdersProof

section CodexAIGCDivisorialLocalOrderSurjectionProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.DivisorialLocalOrderSurjection

open DivisorialBranchOrder DivisorialNormalizationOrders DivisorialCoordinateOrders
  NormalizationOrderLifting DivisorialOrderMorphism
open Algebra.GrothendieckGroup

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem evaluate {W : Opens X.space} (m : divisorialSubmonoid D W) (y : over D W)
    (i : Fin D.count) (hi : label D y.val = i) :
    orderSection D W m y =
      (order D W m i ⟨map D y.val,y.property,hi ▸ label_member D y.val⟩ : ℤ) := by
  subst i
  rfl

set_option maxHeartbeats 470000 in
theorem local_surjective (V : Opens X.space) (s : LocallyConstant (over D V) ℤ)
    (x : X.space) (hx : x ∈ V) :
    ∃ (W : Opens X.space) (h : W ≤ V), x ∈ W ∧
      ∃ g : DivisorialGroupRaw D W,
      completedOrder D W g = ((orderSheaf D).obj.map (homOfLE h).op) s := by
  classical
  let c := Classical.choice (D.adapted x)
  let A : Opens X.space := ⟨c.chart.val.source,c.chart.val.open_source⟩
  obtain ⟨W,hWV,hxW,hWA,hs⟩ := uniform_neighborhood D s ⟨x,hx⟩ A c.contains
  let k (j : Fin c.branches) := values D s ⟨x,hx⟩ (c.label j)
  let a : divisorialSubmonoid D W := ∏ j, branch c W hWA j ^ (k j).toNat
  let b : divisorialSubmonoid D W := ∏ j, branch c W hWA j ^ (-k j).toNat
  refine ⟨W,hWV,hxW,Additive.ofMul (of a) - Additive.ofMul (of b),?_⟩
  rw [map_sub, completedOrder_of,completedOrder_of]
  apply LocallyConstant.ext
  intro y
  let i := label D y.val
  obtain ⟨j,hj,_⟩ := (c.component_equation i (map D y.val) (hWA y.property)).mp (label_member D y.val)
  have he : label D y.val = c.label j := hj.symm
  let q : OnComponent D W (c.label j) := ⟨map D y.val,y.property,he ▸ label_member D y.val⟩
  change orderSection D W a y - orderSection D W b y = s ⟨y.val,hWV y.property⟩
  have hs' : s ⟨y.val,hWV y.property⟩ = k j :=
    (hs y).trans (congrArg (values D s ⟨x,hx⟩) he)
  rw [hs', evaluate D a y (c.label j) he, evaluate D b y (c.label j) he]
  have ha : order D W a (c.label j) q = (k j).toNat :=
    order_product c W hWA (fun l => (k l).toNat) j q
  have hb : order D W b (c.label j) q = (-k j).toNat :=
    order_product c W hWA (fun l => (-k l).toNat) j q
  change (order D W a (c.label j) q : ℤ) - (order D W b (c.label j) q : ℤ) = k j
  rw [ha,hb]
  omega

end CodexAIGC.DivisorialLocalOrderSurjection

#print axioms CodexAIGC.DivisorialLocalOrderSurjection.local_surjective
end CodexAIGCDivisorialLocalOrderSurjectionProof

section CodexAIGCDivisorialCharacteristicProofProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.DivisorialCharacteristicProof

open DivisorialOrderMorphism DivisorialLocalOrderKernel DivisorialLocalOrderSurjection
  DivisorialNormalizationOrders

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

set_option maxHeartbeats 520000 in
theorem characteristicOrder_isIso : IsIso (characteristicOrder D) := by
  let J := Opens.grothendieckTopology X.space
  let F := presheafToSheaf J (ModuleCat ℤ)
  let u := unitCompletionMap D
  let f := presheafOrder D
  let desc := cokernel.desc u f (presheaf_units_zero D)
  let c := (sheafificationAdjunction J (ModuleCat ℤ)).counit.app (orderSheaf D)
  letI : IsIso (F.map desc) :=
    SheafifiedOrderCokernel.isIso u f (presheaf_units_zero D)
      (local_surjective D) (local_kernel D)
  let e := PreservesCokernel.iso F u
  have hu : cokernel.π (F.map u) ≫ e.inv = F.map (cokernel.π u) := by
    rw [← PreservesCokernel.π_iso_hom F u, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hdesc : cokernel.desc (F.map u) (groupOrder D) (group_units_zero D) =
      e.inv ≫ F.map desc ≫ c := by
    apply (cancel_epi (cokernel.π (F.map u))).1
    rw [cokernel.π_desc, ← Category.assoc, hu, ← Functor.map_comp_assoc, cokernel.π_desc]
    rfl
  unfold characteristicOrder
  change IsIso (cokernel.desc (F.map u) (groupOrder D) (group_units_zero D) ≫
    ((TopCat.Sheaf.pushforward (ModuleCat ℤ) (map D)).mapIso
      (LocallyConstantIntegerSheaf.constantIso (normalization D))).inv)
  rw [hdesc]
  infer_instance

theorem divisorialCharacteristic_iso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Nonempty (divisorialCharacteristic D ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℤ) (multipleIntersectionModel D 1).map).obj
        (constantSheaf ℤ (multipleIntersectionModel D 1).analytic.space)) :=
  letI := characteristicOrder_isIso D
  ⟨asIso (characteristicOrder D)⟩

end CodexAIGC.DivisorialCharacteristicProof

#print axioms CodexAIGC.DivisorialCharacteristicProof.divisorialCharacteristic_iso
end CodexAIGCDivisorialCharacteristicProofProof

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CategoryTheory TopologicalSpace NativeModuleSheaves

theorem divisorialCharacteristic_iso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (divisorialCharacteristic D ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℤ) (multipleIntersectionModel D 1).map).obj
        (constantSheaf ℤ (multipleIntersectionModel D 1).analytic.space)) := CodexAIGC.DivisorialCharacteristicProof.divisorialCharacteristic_iso D

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.divisorialCharacteristic_iso
