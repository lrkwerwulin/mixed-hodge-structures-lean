import CodexAIGCKoszulRankOne
import CodexAIGCSymmetricExteriorTransition
import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped TensorProduct BigOperators

namespace CodexAIGC.KoszulRankOneTransition

universe u v
variable {R : Type} [CommRing R]
  {M : Type u} {N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def symmetricEquiv (e : M ≃ₗ[R] N) (a : ℕ) :
    SymmetricPower R (Fin a) M ≃ₗ[R] SymmetricPower R (Fin a) N :=
  LinearEquiv.ofLinear (SymmetricPowerMap.map e.toLinearMap)
    (SymmetricPowerMap.map e.symm.toLinearMap) (by
      apply SymmetricPowerMap.linearMap_ext
      intro v
      simp only [LinearMap.comp_apply, SymmetricPowerMap.map_tprod, LinearMap.id_apply]
      congr 1
      funext i
      exact e.apply_symm_apply (v i)) (by
      apply SymmetricPowerMap.linearMap_ext
      intro v
      simp only [LinearMap.comp_apply, SymmetricPowerMap.map_tprod, LinearMap.id_apply]
      congr 1
      funext i
      exact e.symm_apply_apply (v i))

theorem scalar_prepend_eq (a : ℕ) :
    SymmetricPowerPrepend.map a (1 : R) =
      ((KoszulRankOne.symmetricEquiv a).trans
        (KoszulRankOne.symmetricEquiv (a+1)).symm).toLinearMap := by
  apply SymmetricPowerMap.linearMap_ext
  intro v
  apply (KoszulRankOne.symmetricEquiv (a+1)).injective
  rw [SymmetricPowerPrepend.map_tprod, KoszulRankOne.symmetricEquiv_pure]
  change (∏ i : Fin (a+1), (Fin.cons (1 : R) v) i) =
    KoszulRankOne.symmetricEquiv (a+1)
      ((KoszulRankOne.symmetricEquiv (a+1)).symm (KoszulRankOne.symmetricEquiv a
        (SymmetricPower.tprod R v)))
  rw [LinearEquiv.apply_symm_apply, KoszulRankOne.symmetricEquiv_pure,
    Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul]

theorem scalar_prepend_bijective (a : ℕ) :
    Function.Bijective (SymmetricPowerPrepend.map (R := R) a (1 : R)) := by
  rw [scalar_prepend_eq]
  exact ((KoszulRankOne.symmetricEquiv a).trans
    (KoszulRankOne.symmetricEquiv (a+1)).symm).bijective

/-- Prepending the specified generator of a rank-one module is the actual
invertible symmetric transition. The equation e(x)=1 fixes its normalization. -/
theorem prepend_bijective (e : M ≃ₗ[R] R) (x : M) (hx : e x = 1) (a : ℕ) :
    Function.Bijective (SymmetricPowerPrepend.map (R := R) a x) := by
  let e₀ := symmetricEquiv e a
  let e₁ := symmetricEquiv e (a+1)
  have hc : e₁.toLinearMap.comp (SymmetricPowerPrepend.map a x) =
      (SymmetricPowerPrepend.map a (1 : R)).comp e₀.toLinearMap := by
    exact (hx ▸ SymmetricExteriorTransition.prepend_naturality e.toLinearMap a x)
  have hb : Function.Bijective (fun z => e₁ (SymmetricPowerPrepend.map a x z)) := by
    have he : (fun z => e₁ (SymmetricPowerPrepend.map a x z)) =
        fun z => SymmetricPowerPrepend.map a (1 : R) (e₀ z) :=
      funext fun z => LinearMap.congr_fun hc z
    rw [he]
    exact (scalar_prepend_bijective a).comp e₀.bijective
  constructor
  · intro v w hvw
    apply hb.1
    exact congrArg e₁ hvw
  · intro z
    obtain ⟨v, hv⟩ := hb.2 (e₁ z)
    exact ⟨v, e₁.injective hv⟩

theorem tensor_prepend_bijective (e : M ≃ₗ[R] R) (x : M) (hx : e x = 1) (a : ℕ)
    (V : Type u) [AddCommGroup V] [Module R V] :
    Function.Bijective (TensorProduct.map (SymmetricPowerPrepend.map a x)
      (LinearMap.id : V →ₗ[R] V)) := by
  let s := LinearEquiv.ofBijective (SymmetricPowerPrepend.map (R := R) a x)
    (prepend_bijective e x hx a)
  exact (TensorProduct.congr s (LinearEquiv.refl R V)).bijective

end CodexAIGC.KoszulRankOneTransition

#print axioms CodexAIGC.KoszulRankOneTransition.scalar_prepend_eq
#print axioms CodexAIGC.KoszulRankOneTransition.prepend_bijective
#print axioms CodexAIGC.KoszulRankOneTransition.tensor_prepend_bijective
