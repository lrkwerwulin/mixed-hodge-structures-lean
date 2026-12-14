import CodexAIGCKoszulConstructionBase
import Mathlib.Algebra.Module.Rat

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace Opposite CategoryTheory
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulDlog

-- The integral restriction calculation is from the logarithmic differential module.

private theorem formRestrict_twice {X : AnalyticManifold} {S T U : Set X.space}
    (hst : T ⊆ S) (htu : U ⊆ T) (p : ℕ) (a : HolomorphicForm X S p) :
    formRestrict X htu p (formRestrict X hst p a) =
      formRestrict X (htu.trans hst) p a := by
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X U e then
    (if z ∈ chartDomain X T e then a.val e z else 0) else 0) =
      (if z ∈ chartDomain X U e then a.val e z else 0)
  by_cases hz : z ∈ chartDomain X U e
  · have ht : z ∈ chartDomain X T e := ⟨hz.1, interior_mono htu hz.2⟩
    simp only [if_pos hz, if_pos ht]
  · simp only [if_neg hz]

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable {V W : Opens X.space} (h : W ≤ V)

private theorem dlogDivisorialValue_restrict (m : divisorialSubmonoid D V) :
    (logFormRestrict D h 1) (dlogDivisorialValue D V m) =
      dlogDivisorialValue D W (CodexAIGC.DivisorialRestriction.monoidMap D h m) := by
  let hv : V ⊓ D.openComplement ≤ V := inf_le_left
  let hw : W ⊓ D.openComplement ≤ W := inf_le_left
  let hp : W ⊓ D.openComplement ≤ V ⊓ D.openComplement := inf_le_inf_right _ h
  apply Subtype.ext
  let n := CodexAIGC.DivisorialRestriction.monoidMap D h m
  change formRestrict X hp 1 (coefficientFormMultiply X (V ⊓ D.openComplement) 1
      (divisorInverse D V m) (formRestrict X hv 1 (holomorphicFunctionDerivative X V m.val))) =
    coefficientFormMultiply X (W ⊓ D.openComplement) 1 (divisorInverse D W n)
      (formRestrict X hw 1 (holomorphicFunctionDerivative X W n.val))
  rw [CodexAIGC.HolomorphicRestrictionIdentities.coefficient_restrict X hp]
  have hi : functionRestrict X hp (divisorInverse D V m) = divisorInverse D W n := rfl
  have hn : n.val = functionRestrict X h m.val := CodexAIGC.DivisorialRestriction.monoidMap_val D h m
  rw [hi, formRestrict_twice hv hp, hn, ← CodexAIGC.HolomorphicRestrictionIdentities.derivative_restrict X h,
    formRestrict_twice h hw]

private theorem dlogGroupRaw_restrict (g : DivisorialGroupRaw D V) :
    (logFormRestrict D h 1) (dlogGroupRaw D V g) = dlogGroupRaw D W (CodexAIGC.DivisorialRestriction.groupMap D h g) := by
  let A := LogarithmicForm D W 1
  let u : DivisorialGroupRaw D V →ₗ[ℤ] A := ((logFormRestrict D h 1).restrictScalars ℤ).comp (dlogGroupRaw D V)
  let v : DivisorialGroupRaw D V →ₗ[ℤ] A :=
    (dlogGroupRaw D W).comp (CodexAIGC.DivisorialRestriction.groupMap D h)
  have he : u.toAddMonoidHom.toMultiplicative = v.toAddMonoidHom.toMultiplicative := by
    apply (Algebra.GrothendieckGroup.lift (M := divisorialSubmonoid D V) (G := Multiplicative A)).symm.injective
    apply MonoidHom.ext
    intro m
    apply Multiplicative.toAdd.injective
    change (logFormRestrict D h 1) (dlogGroupRaw D V (Additive.ofMul (Algebra.GrothendieckGroup.of m))) =
      dlogGroupRaw D W (CodexAIGC.DivisorialRestriction.groupMap D h
        (Additive.ofMul (Algebra.GrothendieckGroup.of m)))
    rw [CodexAIGC.DivisorialRestriction.groupMap_of D h]
    exact ((congrArg (logFormRestrict D h 1) ((Classical.choose_spec (exists_dlogGroupRaw D V)).1 m)).trans
      (dlogDivisorialValue_restrict D h m)).trans
        ((Classical.choose_spec (exists_dlogGroupRaw D W)).1 _).symm
  change u g = v g
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he (Additive.toMul g))

/-- The sectionwise rational logarithmic differential commutes with restriction. -/
theorem rational_restrict (y : DivisorialGroupRationalRaw D V) :
    logFormRestrict D h 1 (dlogRationalRaw D V y) =
      dlogRationalRaw D W (rationalGroupRestriction D h y) := by
  let u := ((logFormRestrict D h 1).restrictScalars ℚ).comp (dlogRationalRaw D V)
  let v := (dlogRationalRaw D W).comp (rationalGroupRestriction D h)
  have huv : u = v := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r g
    change (logFormRestrict D h 1) (Classical.choose (exists_dlogRationalRaw D V) (r ⊗ₜ[ℤ] g)) =
      Classical.choose (exists_dlogRationalRaw D W) (rationalGroupRestriction D h (r ⊗ₜ[ℤ] g))
    have hrestrict : rationalGroupRestriction D h (r ⊗ₜ[ℤ] g) =
        r ⊗ₜ[ℤ] DivisorialRestriction.groupMap D h g :=
      TensorProduct.map_tmul (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (DivisorialRestriction.groupMap D h) r g
    rw [hrestrict, (Classical.choose_spec (exists_dlogRationalRaw D V)).1,
      (Classical.choose_spec (exists_dlogRationalRaw D W)).1, map_smul, dlogGroupRaw_restrict]
  exact DFunLike.congr_fun huv y

end CodexAIGC.KoszulDlog

#print axioms CodexAIGC.KoszulDlog.rational_restrict