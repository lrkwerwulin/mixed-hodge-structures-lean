import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.CategoryTheory.Adjunction.Whiskering

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.GroupCompletionAdjunction

def completion : CommMonCat ⥤ ModuleCat ℤ where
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

def multiplicative : ModuleCat ℤ ⥤ CommMonCat where
  obj A := CommMonCat.of (Multiplicative A)
  map f := CommMonCat.ofHom {
    toFun := fun x => Multiplicative.ofAdd (f (Multiplicative.toAdd x))
    map_one' := map_zero f.hom
    map_mul' := map_add f.hom }
  map_id := by intros; rfl
  map_comp := by intros; rfl

private theorem lift_of {M G : Type*} [CommMonoid M] [CommGroup G] (f : M →* G) (m : M) :
    Algebra.GrothendieckGroup.lift f (Algebra.GrothendieckGroup.of m) = f m :=
  DFunLike.congr_fun (Algebra.GrothendieckGroup.lift.symm_apply_apply f) m

def homEquiv (M : CommMonCat) (A : ModuleCat ℤ) :
    (completion.obj M ⟶ A) ≃ (M ⟶ multiplicative.obj A) where
  toFun f := CommMonCat.ofHom
    (f.hom.toAddMonoidHom.toMultiplicative.comp Algebra.GrothendieckGroup.of)
  invFun f := by
    let l : Algebra.GrothendieckGroup M →* Multiplicative A :=
      Algebra.GrothendieckGroup.lift (M := M) (G := Multiplicative A) f.hom
    let b : Additive (Algebra.GrothendieckGroup M) →+ A := {
      toFun := fun x => Multiplicative.toAdd (l (Additive.toMul x))
      map_zero' := l.map_one
      map_add' := l.map_mul }
    exact ModuleCat.ofHom {
      toFun := b
      map_add' := b.map_add
      map_smul' := fun n x => map_intCast_smul b ℤ ℤ n x }
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h : Algebra.GrothendieckGroup.lift
        (f.hom.toAddMonoidHom.toMultiplicative.comp Algebra.GrothendieckGroup.of) =
        f.hom.toAddMonoidHom.toMultiplicative :=
      Algebra.GrothendieckGroup.lift.apply_symm_apply _
    exact congrArg (fun u => Multiplicative.toAdd (u (Additive.toMul x))) h
  right_inv f := by
    apply CommMonCat.hom_ext
    change (Algebra.GrothendieckGroup.lift (G := Multiplicative A) f.hom).comp
      Algebra.GrothendieckGroup.of = f.hom
    exact (Algebra.GrothendieckGroup.lift (G := Multiplicative A)).symm_apply_apply f.hom

def adj : completion ⊣ multiplicative :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv
    homEquiv_naturality_left_symm := by
      intro M N A f g
      have h : Algebra.GrothendieckGroup.lift (G := Multiplicative A) (g.hom.comp f.hom) =
          (Algebra.GrothendieckGroup.lift (G := Multiplicative A) g.hom).comp
            (Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp f.hom)) := by
        apply (Algebra.GrothendieckGroup.lift (M := M) (G := Multiplicative A)).symm.injective
        change (Algebra.GrothendieckGroup.lift (G := Multiplicative A) (g.hom.comp f.hom)).comp
          Algebra.GrothendieckGroup.of =
          ((Algebra.GrothendieckGroup.lift (G := Multiplicative A) g.hom).comp
            (Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp f.hom))).comp
              Algebra.GrothendieckGroup.of
        apply MonoidHom.ext
        intro m
        simp only [MonoidHom.comp_apply, lift_of]
        rfl
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact congrArg (fun u => Multiplicative.toAdd (u (Additive.toMul x))) h
    homEquiv_naturality_right := by
      intros
      apply CommMonCat.hom_ext
      ext m
      rfl }

theorem unit_apply (M : CommMonCat) (m : M) :
    (adj.unit.app M) m = Multiplicative.ofAdd (Additive.ofMul (Algebra.GrothendieckGroup.of m)) := rfl

theorem whisker_homEquiv_app {I : Type*} [Category I] (M : I ⥤ CommMonCat)
    (A : I ⥤ ModuleCat ℤ) (f : M ⋙ completion ⟶ A) (V : I) (m : M.obj V) :
    (((Adjunction.whiskerRight I adj).homEquiv M A) f).app V m =
      Multiplicative.ofAdd ((f.app V).hom (Additive.ofMul (Algebra.GrothendieckGroup.of m))) := by
  rw [Adjunction.homEquiv_unit]
  rfl

end CodexAIGC.GroupCompletionAdjunction
