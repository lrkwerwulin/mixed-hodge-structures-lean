import CodexAIGCPetersSteenbrinkCh04HolomorphicFunctions
import CodexAIGCPetersSteenbrinkCh04Sec04LogStructures
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import CodexAIGCHolomorphicFunctionComposition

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
            (fun x => analyticAt_inv (m.property ⟨x.val, x.property.1⟩ x.property.2))).property⟩, by sorry⟩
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

/-- Both sides use genuine sheafified group completions; on the right completion
of the sheaf of units is canonically the additive form of that group sheaf. -/
theorem divisorial_groupCompletion_meromorphic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    IsIso (groupCompletionMap (divisorialToMeromorphicUnits D)) := by sorry

def divisorialCharacteristic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : ModuleSheaf ℤ X.space :=
  cokernel (groupCompletionMap (divisorialUnitsInclusion D))

theorem divisorialCharacteristic_iso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (divisorialCharacteristic D ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℤ) (multipleIntersectionModel D 1).map).obj
        (constantSheaf ℤ (multipleIntersectionModel D 1).analytic.space)) := by sorry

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

theorem exponential_kernel {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Nonempty (kernel (exponentialSheaf D) ≅ constantSheaf ℤ X.space) := by sorry

theorem exponential_cokernel {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Nonempty (cokernel (exponentialSheaf D) ≅ divisorialCharacteristic D) := by sorry

theorem constant_directImage_open {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (constantSheaf ℤ X.space ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion).obj
        (constantSheaf ℤ (TopCat.of D.openComplement))) := by sorry

theorem first_directImage_integer {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (divisorialCharacteristic D ≅
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) 1).obj
        (godementDirectImageConstant ℤ D))) := by sorry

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

theorem exponentialComplex_cohomology {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (q : ℤ) :
    Nonempty (
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) q).obj
        (exponentialComplex D)) ≅
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) q).obj
        (canonicalSubcomplex (godementDirectImageConstant ℤ D) 1 : Complex ℤ X.space))) :=
  by sorry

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
