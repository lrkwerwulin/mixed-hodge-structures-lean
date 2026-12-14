import CodexAIGCKoszulBranchCycles
import CodexAIGCKoszulStalkCokernel
import CodexAIGCConstantSheafConnectedSections
import CodexAIGCKoszulRankOneTransition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace CodexAIGC.KoszulKernelOneStalk

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

theorem one_germ_ne_zero (x : X.space) (V : Opens X.space) (hx : x ∈ V) :
    (koszulHolomorphicRational X).germ V x hx (1 : HolomorphicFunction X V) ≠ 0 := by
  let P := koszulHolomorphicRational X
  intro h
  have hz : P.germ V x hx (0 : HolomorphicFunction X V) = 0 := map_zero _
  have he : P.germ V x hx (1 : HolomorphicFunction X V) =
      P.germ V x hx (0 : HolomorphicFunction X V) := h.trans hz.symm
  obtain ⟨W, hxW, iU, iV, hW⟩ := P.germ_eq x hx hx _ _ he
  have hv := congrArg (fun f : HolomorphicFunction X W => f.val ⟨x, hxW⟩) hW
  change (1 : ℂ) = 0 at hv
  exact one_ne_zero hv

/-- The actual germ of the constant one, in the linear kernel of the
normalized exponential on stalks. -/
def one (x : X.space) : (KoszulRationalExponential.stalk D x).hom.ker := by
  let P := koszulHolomorphicRational X
  let Q := koszulDivisorialRational D
  let hx : x ∈ (⊤ : Opens X.space) := trivial
  refine ⟨P.germ ⊤ x hx (1 : HolomorphicFunction X ⊤), ?_⟩
  apply LinearMap.mem_ker.mpr
  exact (KoszulRationalExponential.stalk_germ D x ⊤ hx 1).trans
    ((congrArg (fun y => Q.germ ⊤ x hx y) (KoszulBranchCycles.exponential_one D ⊤)).trans
      (map_zero _))

theorem one_ne_zero (x : X.space) : one D x ≠ 0 := by
  intro h
  exact one_germ_ne_zero x ⊤ trivial (congrArg Subtype.val h)

/-- The existing kernel theorem supplies rank one; this equivalence is
used only for dimension, before its basis is normalized on the actual one. -/
def rankOneEquiv (x : X.space) : (KoszulRationalExponential.stalk D x).hom.ker ≃ₗ[ℚ] ℚ := by
  let G := TopCat.Sheaf.forget (ModuleCat ℚ) X.space ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  let k := Classical.choice (exponentialRational_kernel D)
  let g := ConstantSheafConnectedSections.generator ℚ X.space x ⊤ trivial
  letI : IsIso g := ConstantSheafConnectedSections.generator_iso ℚ X.space x ⊤ trivial
  let e : ModuleCat.of ℚ (KoszulRationalExponential.stalk D x).hom.ker ≅ ModuleCat.of ℚ ℚ :=
    (KoszulRationalExponential.kernelStalkIso D x).symm ≪≫ G.mapIso k ≪≫ (asIso g).symm
  exact e.toLinearEquiv

theorem exists_normalized_basis (x : X.space) :
    ∃ e : (KoszulRationalExponential.stalk D x).hom.ker ≃ₗ[ℚ] ℚ, e (one D x) = 1 := by
  let e := rankOneEquiv D x
  let a := e (one D x)
  have ha : a ≠ 0 := by
    intro h
    apply one_ne_zero D x
    apply e.injective
    exact h.trans (map_zero e).symm
  let s : ℚ ≃ₗ[ℚ] ℚ := LinearEquiv.ofLinear
    (a⁻¹ • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
    (a • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (by
      apply LinearMap.ext
      intro r
      change a⁻¹ * (a * r) = r
      rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]) (by
      apply LinearMap.ext
      intro r
      change a * (a⁻¹ * r) = r
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul])
  refine ⟨e.trans s, ?_⟩
  change a⁻¹ * a = 1
  exact inv_mul_cancel₀ ha

/-- The symmetric part of the genuine stage transition is invertible
on every stalk, with its actual kernel-one generator fixed. -/
theorem prepend_bijective (x : X.space) (a : ℕ) :
    Function.Bijective (SymmetricPowerPrepend.map (R := ℚ) a (one D x)) := by
  obtain ⟨e, he⟩ := exists_normalized_basis D x
  exact KoszulRankOneTransition.prepend_bijective e (one D x) he a

theorem class_prepend_bijective (x : X.space) (a q : ℕ) :
    Function.Bijective (TensorProduct.map (SymmetricPowerPrepend.map a (one D x))
      (LinearMap.id : (⋀[ℚ]^q
        (↑((koszulDivisorialRational D).stalk x) ⧸ (KoszulRationalExponential.stalk D x).hom.range))
          →ₗ[ℚ] _)) := by
  obtain ⟨e, he⟩ := exists_normalized_basis D x
  exact KoszulRankOneTransition.tensor_prepend_bijective e (one D x) he a _

end CodexAIGC.KoszulKernelOneStalk

#print axioms CodexAIGC.KoszulKernelOneStalk.one_germ_ne_zero
#print axioms CodexAIGC.KoszulKernelOneStalk.exists_normalized_basis
#print axioms CodexAIGC.KoszulKernelOneStalk.prepend_bijective
#print axioms CodexAIGC.KoszulKernelOneStalk.class_prepend_bijective
