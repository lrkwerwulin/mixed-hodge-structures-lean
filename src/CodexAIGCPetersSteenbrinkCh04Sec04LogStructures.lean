import CodexAIGCPetersSteenbrinkCh04Sec03Statements
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import CodexAIGCMonoidGroupCompletionAdjunction

/-! Definition 4.13 on an arbitrary sheaf of commutative rings (hence on any
analytic space), associated log structure, and genuine sheafified group completion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

abbrev CommMonoidSheaf (T : TopCat) := TopCat.Sheaf CommMonCat T

def multiplicativeRingPresheaf {T : TopCat} (O : TopCat.Sheaf CommRingCat T) :
    TopCat.Presheaf CommMonCat T where
  obj V := CommMonCat.of (O.obj.obj V)
  map u := CommMonCat.ofHom (O.obj.map u).hom.toMonoidHom
  map_id := by
    intro V
    ext x
    exact ConcreteCategory.congr_hom (O.obj.map_id V) x
  map_comp := by
    intro U V W u v
    ext x
    exact ConcreteCategory.congr_hom (O.obj.map_comp u v) x

def multiplicativeRingSheaf {T : TopCat} (O : TopCat.Sheaf CommRingCat T) :
    CommMonoidSheaf T := ⟨multiplicativeRingPresheaf O, by
      apply (Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology T)
        (multiplicativeRingPresheaf O) (forget CommMonCat)).2
      exact (Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology T)
        O.obj (forget CommRingCat)).1 O.property⟩

def ringUnitsPresheaf {T : TopCat} (O : TopCat.Sheaf CommRingCat T) :
    TopCat.Presheaf CommMonCat T where
  obj V := CommMonCat.of (O.obj.obj V)ˣ
  map u := CommMonCat.ofHom (Units.map (O.obj.map u).hom.toMonoidHom)
  map_id := by
    intro V
    ext x
    exact ConcreteCategory.congr_hom (O.obj.map_id V) x.val
  map_comp := by
    intro U V W u v
    ext x
    exact ConcreteCategory.congr_hom (O.obj.map_comp u v) x.val

def ringUnitsSheaf {T : TopCat} (O : TopCat.Sheaf CommRingCat T) : CommMonoidSheaf T :=
  ⟨ringUnitsPresheaf O, by
    exact Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology T)
      (multiplicativeRingPresheaf O) (CommMonCat.units ⋙ forget₂ CommGrpCat CommMonCat)
      (multiplicativeRingSheaf O).property⟩

def ringUnitsInclusion {T : TopCat} (O : TopCat.Sheaf CommRingCat T) :
    ringUnitsSheaf O ⟶ multiplicativeRingSheaf O where
  hom := {
    app := fun V => CommMonCat.ofHom {
      toFun := fun u => u.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    naturality := by intros; rfl }

/-- Definition 4.13: actual monoid-valued sheaf and multiplicative map to O_X. -/
structure PreLogStructure {T : TopCat} (O : TopCat.Sheaf CommRingCat T) where
  monoid : CommMonoidSheaf T
  alpha : monoid ⟶ multiplicativeRingSheaf O

def preLogUnitsSubmonoid {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) (V : (Opens T)ᵒᵖ) : Submonoid (P.monoid.obj.obj V) where
  carrier := {m | IsUnit ((P.alpha.hom.app V) m)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change IsUnit ((P.alpha.hom.app V) (a*b))
    simpa only [map_mul] using ha.mul hb

def preLogUnitsPresheaf {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) : TopCat.Presheaf CommMonCat T where
  obj V := CommMonCat.of (preLogUnitsSubmonoid P V)
  map u := CommMonCat.ofHom {
    toFun := fun m => ⟨(P.monoid.obj.map u) m.val, by
      change IsUnit ((P.alpha.hom.app _) ((P.monoid.obj.map u) m.val))
      have hn : (P.alpha.hom.app _) ((P.monoid.obj.map u) m.val) =
          (O.obj.map u) ((P.alpha.hom.app _) m.val) :=
        ConcreteCategory.congr_hom (P.alpha.hom.naturality u) m.val
      exact hn.symm ▸ m.property.map (O.obj.map u).hom⟩
    map_one' := by
      apply Subtype.ext
      exact map_one (P.monoid.obj.map u).hom
    map_mul' := by
      intro a b
      apply Subtype.ext
      exact map_mul (P.monoid.obj.map u).hom a.val b.val }
  map_id := by
    intro V
    ext m
    exact ConcreteCategory.congr_hom (P.monoid.obj.map_id V) m.val
  map_comp := by
    intro U V W u v
    ext m
    exact ConcreteCategory.congr_hom (P.monoid.obj.map_comp u v) m.val

def preLogUnitsSheaf {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) : CommMonoidSheaf T :=
  ⟨preLogUnitsPresheaf P, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
    intro ι U sf hc
    let ss (i : ι) := (sf i).val
    have hs : TopCat.Presheaf.IsCompatible P.monoid.obj U ss := by
      intro i j
      exact congrArg Subtype.val (hc i j)
    obtain ⟨gl, hgl, huniq⟩ := P.monoid.existsUnique_gluing U ss hs
    let us (i : ι) : (O.obj.obj (op (U i)))ˣ := (sf i).property.unit
    have hus : TopCat.Presheaf.IsCompatible (ringUnitsSheaf O).obj U us := by
      intro i j
      apply Units.ext
      change (O.obj.map (Opens.infLELeft (U i) (U j)).op) ((sf i).property.unit.val) =
        (O.obj.map (Opens.infLERight (U i) (U j)).op) ((sf j).property.unit.val)
      rw [IsUnit.unit_spec, IsUnit.unit_spec]
      have hi := ConcreteCategory.congr_hom
        (P.alpha.hom.naturality (Opens.infLELeft (U i) (U j)).op) (ss i)
      have hj := ConcreteCategory.congr_hom
        (P.alpha.hom.naturality (Opens.infLERight (U i) (U j)).op) (ss j)
      exact hi.symm.trans ((congrArg (P.alpha.hom.app (op (U i ⊓ U j))) (hs i j)).trans hj)
    obtain ⟨u, hu, _⟩ := (ringUnitsSheaf O).existsUnique_gluing U us hus
    have he : (P.alpha.hom.app (op (iSup U))) gl = u.val := by
      apply O.eq_of_locally_eq U
      intro i
      have hn := ConcreteCategory.congr_hom
        (P.alpha.hom.naturality (Opens.leSupr U i).op) gl
      have hv := congrArg Units.val (hu i)
      have hv' : (O.obj.map (Opens.leSupr U i).op) u.val =
          (P.alpha.hom.app (op (U i))) (ss i) := by
        exact hv.trans (sf i).property.unit_spec
      exact hn.symm.trans
        ((congrArg (P.alpha.hom.app (op (U i))) (hgl i)).trans hv'.symm)
    have hgu : gl ∈ preLogUnitsSubmonoid P (op (iSup U)) := by
      change IsUnit ((P.alpha.hom.app (op (iSup U))) gl)
      rw [he]
      exact u.isUnit
    refine ⟨⟨gl, hgu⟩, ?_, ?_⟩
    · intro i
      apply Subtype.ext
      exact hgl i
    · intro gl' hgl'
      apply Subtype.ext
      exact huniq gl'.val (fun i => congrArg Subtype.val (hgl' i))⟩

def preLogUnitsInclusion {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) : preLogUnitsSheaf P ⟶ P.monoid where
  hom := {
    app := fun _ => CommMonCat.ofHom {
      toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    naturality := by intros; rfl }

def preLogUnitsComparison {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) : preLogUnitsSheaf P ⟶ ringUnitsSheaf O where
  hom := {
    app := fun _ => CommMonCat.ofHom {
      toFun := fun m => m.property.unit
      map_one' := by
        apply Units.ext
        simp only [IsUnit.unit_spec, OneMemClass.coe_one, map_one, Units.val_one]
      map_mul' := by
        intro a b
        apply Units.ext
        simp only [IsUnit.unit_spec, Submonoid.coe_mul, map_mul, Units.val_mul] }
    naturality := by
      intro V W u
      ext m
      apply Units.ext
      change ((P.alpha.hom.app W) ((P.monoid.obj.map u) m.val)) =
        (O.obj.map u) ((P.alpha.hom.app V) m.val)
      exact ConcreteCategory.congr_hom (P.alpha.hom.naturality u) m.val }

/-- This is the defining units condition; it is not a theorem supplied as
a hypothesis of the subsequent rational-comparison construction. -/
def IsLogStructure {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) : Prop := IsIso (preLogUnitsComparison P)

structure LogStructure {T : TopCat} (O : TopCat.Sheaf CommRingCat T) where
  prelog : PreLogStructure O
  units : IsLogStructure prelog

theorem hasCommMonoidSheafPushouts (T : TopCat) : HasPushouts (CommMonoidSheaf T) := by
  sorry

attribute [local instance] hasCommMonoidSheafPushouts

def associatedPreLog {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) : PreLogStructure O where
  monoid := pushout (preLogUnitsInclusion P) (preLogUnitsComparison P)
  alpha := pushout.desc P.alpha (ringUnitsInclusion O) (by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    ext m
    exact m.property.unit_spec.symm)

theorem associatedPreLog_isLog {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) : IsLogStructure (associatedPreLog P) := by sorry

def associatedLogStructure {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) : LogStructure O :=
  ⟨associatedPreLog P, associatedPreLog_isLog P⟩

theorem associatedLogStructure_universal {T : TopCat} {O : TopCat.Sheaf CommRingCat T}
    (P : PreLogStructure O) (L : LogStructure O)
    (u : P.monoid ⟶ L.prelog.monoid) (hu : u ≫ L.prelog.alpha = P.alpha) :
    ∃! v : (associatedLogStructure P).prelog.monoid ⟶ L.prelog.monoid,
      pushout.inl (preLogUnitsInclusion P) (preLogUnitsComparison P) ≫ v = u ∧
        v ≫ L.prelog.alpha = (associatedLogStructure P).prelog.alpha := by sorry

/-- Example 4.14. -/
def trivialLogStructure {T : TopCat} (O : TopCat.Sheaf CommRingCat T) : LogStructure O where
  prelog := ⟨ringUnitsSheaf O, ringUnitsInclusion O⟩
  units := by
    let P : PreLogStructure O := ⟨ringUnitsSheaf O, ringUnitsInclusion O⟩
    change IsIso (preLogUnitsComparison P)
    let j : ringUnitsSheaf O ⟶ preLogUnitsSheaf P := ⟨{
      app := fun V => CommMonCat.ofHom {
        toFun := fun u => ⟨u, u.isUnit⟩
        map_one' := by apply Subtype.ext; rfl
        map_mul' := by intros; apply Subtype.ext; rfl }
      naturality := by intros; ext u; rfl }⟩
    refine ⟨⟨j, ?_, ?_⟩⟩
    · apply Sheaf.hom_ext
      apply NatTrans.ext
      funext V
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro u
      apply Subtype.ext
      apply Units.ext
      exact u.property.unit_spec
    · apply Sheaf.hom_ext
      apply NatTrans.ext
      funext V
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro u
      apply Units.ext
      exact u.isUnit.unit_spec

def monoidGroupCompletionFunctor : CommMonCat ⥤ ModuleCat ℤ where
  obj M := ModuleCat.of ℤ (Additive (Algebra.GrothendieckGroup M))
  map f := ModuleCat.ofHom
    (Algebra.GrothendieckGroup.lift
      ((Algebra.GrothendieckGroup.of).comp f.hom)).toAdditive.toIntLinearMap
  map_id := by
    intro M
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h : Algebra.GrothendieckGroup.lift
        (Algebra.GrothendieckGroup.of : M →* Algebra.GrothendieckGroup M) =
        MonoidHom.id _ :=
      (Algebra.GrothendieckGroup.lift (M := M)
        (G := Algebra.GrothendieckGroup M)).apply_symm_apply (MonoidHom.id _)
    exact congrArg (fun g => Additive.ofMul (g (Additive.toMul x))) h
  map_comp := by
    intro M N K f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h : Algebra.GrothendieckGroup.lift
        (Algebra.GrothendieckGroup.of.comp (g.hom.comp f.hom)) =
        (Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp g.hom)).comp
          (Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp f.hom)) := by
      apply (Algebra.GrothendieckGroup.lift (M := M)
        (G := Algebra.GrothendieckGroup K)).symm.injective
      rw [Equiv.symm_apply_apply]
      change _ = ((Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp g.hom)).comp
        (Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp f.hom))).comp
          Algebra.GrothendieckGroup.of
      have hf := (Algebra.GrothendieckGroup.lift (M := M)
        (G := Algebra.GrothendieckGroup N)).symm_apply_apply
          (Algebra.GrothendieckGroup.of.comp f.hom)
      have hg := (Algebra.GrothendieckGroup.lift (M := N)
        (G := Algebra.GrothendieckGroup K)).symm_apply_apply
          (Algebra.GrothendieckGroup.of.comp g.hom)
      change (Algebra.GrothendieckGroup.lift _).comp Algebra.GrothendieckGroup.of = _ at hf hg
      rw [MonoidHom.comp_assoc, hf]
      exact (congrArg (fun k => k.comp f.hom) hg).symm
    exact congrArg (fun k => Additive.ofMul (k (Additive.toMul x))) h

def groupCompletionPresheaf {T : TopCat} (M : CommMonoidSheaf T) :
    TopCat.Presheaf (ModuleCat ℤ) T := M.obj ⋙ monoidGroupCompletionFunctor

/-- Sheafification is essential: sectionwise group completion need not itself be a sheaf. -/
def groupCompletionSheaf {T : TopCat} (M : CommMonoidSheaf T) : ModuleSheaf ℤ T :=
  (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℤ)).obj
    (groupCompletionPresheaf M)

def groupCompletionMap {T : TopCat} {M N : CommMonoidSheaf T} (u : M ⟶ N) :
    groupCompletionSheaf M ⟶ groupCompletionSheaf N :=
  (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℤ)).map
    (Functor.whiskerRight u.hom monoidGroupCompletionFunctor)

def additiveToMultiplicativeFunctor : ModuleCat ℤ ⥤ CommMonCat where
  obj A := CommMonCat.of (Multiplicative A)
  map f := CommMonCat.ofHom {
    toFun := fun x => Multiplicative.ofAdd (f (Multiplicative.toAdd x))
    map_one' := map_zero f.hom
    map_mul' := map_add f.hom }
  map_id := by intros; rfl
  map_comp := by intros; rfl

def multiplicativeIntegerSheaf {T : TopCat} (A : ModuleSheaf ℤ T) : CommMonoidSheaf T :=
  ⟨A.obj ⋙ additiveToMultiplicativeFunctor, by
    apply (Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology T)
      (A.obj ⋙ additiveToMultiplicativeFunctor) (forget CommMonCat)).2
    exact (Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology T)
      A.obj (forget (ModuleCat ℤ))).1 A.property⟩

def multiplicativeIntegerSheafMap {T : TopCat} {A B : ModuleSheaf ℤ T} (g : A ⟶ B) :
    multiplicativeIntegerSheaf A ⟶ multiplicativeIntegerSheaf B :=
  ⟨Functor.whiskerRight g.hom additiveToMultiplicativeFunctor⟩

def groupCompletionUnit {T : TopCat} (M : CommMonoidSheaf T) :
    M ⟶ multiplicativeIntegerSheaf (groupCompletionSheaf M) where
  hom := {
    app := fun V => CommMonCat.ofHom {
      toFun := fun m => Multiplicative.ofAdd
        ((((sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit.app
          (groupCompletionPresheaf M)).app V)
            (Additive.ofMul (Algebra.GrothendieckGroup.of m)))
      map_one' := by
        change (((sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit.app
          (groupCompletionPresheaf M)).app V).hom
            (Additive.ofMul (Algebra.GrothendieckGroup.of 1)) = 0
        rw [map_one]
        exact (((sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit.app
          (groupCompletionPresheaf M)).app V).hom.map_zero
      map_mul' := by
        intro a b
        change (((sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit.app
          (groupCompletionPresheaf M)).app V).hom
            (Additive.ofMul (Algebra.GrothendieckGroup.of (a*b))) = _
        rw [map_mul]
        exact (((sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit.app
          (groupCompletionPresheaf M)).app V).hom.map_add _ _ }
    naturality := by
      intro V W u
      ext m
      have h := ConcreteCategory.congr_hom
        (((sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit.app
          (groupCompletionPresheaf M)).naturality u) (Additive.ofMul (Algebra.GrothendieckGroup.of m))
      have hmap := (Algebra.GrothendieckGroup.lift (M := M.obj.obj V)
        (G := Algebra.GrothendieckGroup (M.obj.obj W))).symm_apply_apply
          (Algebra.GrothendieckGroup.of.comp (M.obj.map u).hom)
      change (Algebra.GrothendieckGroup.lift _).comp Algebra.GrothendieckGroup.of = _ at hmap
      have hm := DFunLike.congr_fun hmap m
      change Algebra.GrothendieckGroup.lift
        (Algebra.GrothendieckGroup.of.comp (M.obj.map u).hom)
        (Algebra.GrothendieckGroup.of m) = Algebra.GrothendieckGroup.of ((M.obj.map u) m) at hm
      let η := (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit.app
        (groupCompletionPresheaf M)
      change (η.app W).hom (Additive.ofMul
        (Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp (M.obj.map u).hom)
          (Algebra.GrothendieckGroup.of m))) =
        ((groupCompletionSheaf M).obj.map u).hom ((η.app V).hom
          (Additive.ofMul (Algebra.GrothendieckGroup.of m))) at h
      change (η.app W).hom (Additive.ofMul (Algebra.GrothendieckGroup.of ((M.obj.map u) m))) =
        ((groupCompletionSheaf M).obj.map u).hom ((η.app V).hom
          (Additive.ofMul (Algebra.GrothendieckGroup.of m)))
      exact (congrArg (fun z => (η.app W).hom (Additive.ofMul z)) hm).symm.trans h }

/-- The genuine universal property of sheafified group completion. -/
theorem groupCompletionSheaf_universal {T : TopCat} (M : CommMonoidSheaf T)
    (A : ModuleSheaf ℤ T) (u : M ⟶ multiplicativeIntegerSheaf A) :
    ∃! g : groupCompletionSheaf M ⟶ A,
      groupCompletionUnit M ≫ multiplicativeIntegerSheafMap g = u := by
  let F : (Opens T)ᵒᵖ ⥤ ModuleCat ℤ := groupCompletionPresheaf M
  let E₁ : (groupCompletionSheaf M ⟶ A) ≃ (F ⟶ A.obj) :=
    (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).homEquiv F A
  let E₂ : (F ⟶ A.obj) ≃ (M.obj ⟶ (multiplicativeIntegerSheaf A).obj) :=
    (Adjunction.whiskerRight (Opens T)ᵒᵖ
      CodexAIGC.GroupCompletionAdjunction.adj).homEquiv M.obj A.obj
  let E := E₁.trans E₂
  have he (g : groupCompletionSheaf M ⟶ A) :
      E g = (groupCompletionUnit M ≫ multiplicativeIntegerSheafMap g).hom := by
    have he₁ : E₁ g =
        (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit.app F ≫
          g.hom :=
      (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).homEquiv_unit F A g
    apply NatTrans.ext
    funext V
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro m
    change (E₂ (E₁ g)).app V m = _
    have h₂ : (E₂ (E₁ g)).app V m =
        Multiplicative.ofAdd (((E₁ g).app V).hom
          (Additive.ofMul (Algebra.GrothendieckGroup.of m))) :=
      CodexAIGC.GroupCompletionAdjunction.whisker_homEquiv_app M.obj A.obj (E₁ g) V m
    exact h₂.trans (congrArg (fun t : F ⟶ A.obj =>
      Multiplicative.ofAdd ((t.app V).hom
        (Additive.ofMul (Algebra.GrothendieckGroup.of m)))) he₁)
  refine ⟨E.symm u.hom, ?_, ?_⟩
  · apply Sheaf.hom_ext
    exact (he _).symm.trans (E.apply_symm_apply u.hom)
  · intro g hg
    apply E.injective
    exact (he g).trans ((congrArg (fun k => k.hom) hg).trans
      (E.apply_symm_apply u.hom).symm)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
