import CodexAIGCPetersSteenbrinkCh04Sec04LogStructures
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.GroupTheory.MonoidLocalization.Maps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Algebra.GrothendieckGroup
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.CompletionLocalFractions

private theorem lift_of {M G : Type} [CommMonoid M] [CommGroup G]
    (f : M →* G) (a : M) : lift f (of a) = f a :=
  DFunLike.congr_fun (lift.symm_apply_apply f) a

private theorem of_surjective {G : Type} [CommGroup G] :
    Function.Surjective (of : G →* Algebra.GrothendieckGroup G) := by
  intro z
  let S : Submonoid G := ⊤
  obtain ⟨⟨a,b⟩, h⟩ := (Localization.monoidOf S).surj z
  refine ⟨a / b.val, mul_right_cancel (b := of b.val) ?_⟩
  change z * of b.val = of a at h
  rw [← map_mul, div_mul_cancel]
  exact h.symm

private theorem completion_map_of {M N : CommMonCat.{0}} (f : M ⟶ N) (a : M) :
    monoidGroupCompletionFunctor.map f (Additive.ofMul (of a)) =
      Additive.ofMul (of (f a)) :=
  congrArg Additive.ofMul (lift_of (of.comp f.hom) a)

private theorem completion_map_injective {M N : CommMonCat.{0}} [IsCancelMul N] (f : M ⟶ N)
    (hf : Function.Injective f) : Function.Injective (monoidGroupCompletionFunctor.map f) := by
  let l := lift (of.comp f.hom)
  have hl : Function.Injective l := by
    let S : Submonoid M := ⊤
    change Function.Injective ((Localization.monoidOf S).lift (fun _ => Group.isUnit _))
    apply (Submonoid.LocalizationMap.lift_injective_iff _ _).mpr
    intro a b
    refine ⟨?_, fun h => congrArg of (hf (of_injective h))⟩
    intro h
    have hh := congrArg l h
    change l (of a) = l (of b) at hh
    simpa only [l, lift_of, MonoidHom.comp_apply] using hh
  intro a b h
  exact congrArg Additive.ofMul (hl (congrArg Additive.toMul h))

/-- A locally fraction-surjective embedding into the original sheaf of units
induces an isomorphism after sheafified group completion. -/
theorem isIso {T : TopCat.{0}} {M : CommMonoidSheaf T} {O : TopCat.Sheaf CommRingCat T}
    (f : M ⟶ ringUnitsSheaf O)
    (hi : ∀ V, Function.Injective (f.hom.app V))
    (hs : ∀ (U : Opens T) (u : (O.obj.obj (op U))ˣ) (x : T), x ∈ U →
      ∃ (W : Opens T) (j : W ⟶ U), x ∈ W ∧
        ∃ a b : M.obj.obj (op W), f.hom.app (op W) a =
          (ringUnitsSheaf O).obj.map j.op u * f.hom.app (op W) b) :
    IsIso (groupCompletionMap f) := by
  let J := Opens.grothendieckTopology T
  let k := Functor.whiskerRight f.hom monoidGroupCompletionFunctor
  letI : Presheaf.IsLocallyInjective J k := by
    apply Presheaf.isLocallyInjective_of_injective
    intro V
    letI : IsCancelMul ((ringUnitsSheaf O).obj.obj V) :=
      inferInstanceAs (IsCancelMul ((O.obj.obj V)ˣ))
    exact completion_map_injective (f.hom.app V) (hi V)
  letI : Presheaf.IsLocallySurjective J k := ⟨by
    intro U s x hx
    obtain ⟨u, hu⟩ := of_surjective (G := (O.obj.obj (op U))ˣ) (Additive.toMul s)
    have hs' : s = Additive.ofMul (of u) := (congrArg Additive.ofMul hu).symm
    obtain ⟨W, j, hxW, a, b, ha⟩ := hs U u x hx
    refine ⟨W, j, ⟨Additive.ofMul (of a) - Additive.ofMul (of b), ?_⟩, hxW⟩
    change (monoidGroupCompletionFunctor.map (f.hom.app (op W)))
      (Additive.ofMul (of a) - Additive.ofMul (of b)) =
        (monoidGroupCompletionFunctor.map ((ringUnitsSheaf O).obj.map j.op)) s
    rw [hs', map_sub]
    let fW := f.hom.app (op W)
    let r := (ringUnitsSheaf O).obj.map j.op
    calc
      _ = Additive.ofMul (of (fW a)) - Additive.ofMul (of (fW b)) :=
        congrArg₂ (· - ·) (completion_map_of fW a) (completion_map_of fW b)
      _ = Additive.ofMul (of (r u)) := by
        apply sub_eq_iff_eq_add.mpr
        exact congrArg Additive.ofMul ((congrArg of ha).trans (map_mul of _ _))
      _ = _ := (completion_map_of r u).symm⟩
  exact (J.W_iff k).mp (J.W_of_isLocallyBijective k)

end CodexAIGC.CompletionLocalFractions

#print axioms CodexAIGC.CompletionLocalFractions.isIso
