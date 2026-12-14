import CodexAIGCRealAlgebraHomDescent
import CodexAIGCDeligneTorusLaurentUniversalProperty

/-! Canonical coefficient conjugation is a genuine real algebra
involution on the complexification of every commutative real algebra.
The induced operation on units has no reducedness or domain requirement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable (B : Type u) [CommRing B] [Algebra ℝ B]

def targetConjugationHom : RealComplexification.Carrier B →ₐ[ℝ]
    RealComplexification.Carrier B :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ B)

@[simp] theorem targetConjugationHom_tmul (z : ℂ) (b : B) :
    targetConjugationHom B (z ⊗ₜ[ℝ] b) = (starRingEnd ℂ z) ⊗ₜ[ℝ] b := rfl

theorem targetConjugationHom_eq_conj (x : RealComplexification.Carrier B) :
    targetConjugationHom B x = RealComplexification.conj x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z b => simp only [targetConjugationHom_tmul,RealComplexification.conj_tmul]; rfl

theorem targetConjugationHom_involutive : Function.Involutive (targetConjugationHom B) := by
  intro x
  rw [targetConjugationHom_eq_conj,targetConjugationHom_eq_conj,
    RealComplexification.conj_conj]

def targetConjugation : RealComplexification.Carrier B ≃ₐ[ℝ]
    RealComplexification.Carrier B :=
  AlgEquiv.ofBijective (targetConjugationHom B) (targetConjugationHom_involutive B).bijective

def targetUnitConjugation : (RealComplexification.Carrier B)ˣ →*
    (RealComplexification.Carrier B)ˣ :=
  Units.map (targetConjugation B).toMonoidHom

theorem targetUnitConjugation_involutive : Function.Involutive (targetUnitConjugation B) := by
  intro u
  apply Units.ext
  exact targetConjugationHom_involutive B (u : RealComplexification.Carrier B)

@[simp] theorem targetUnitConjugation_coe (u : (RealComplexification.Carrier B)ˣ) :
    (targetUnitConjugation B u : RealComplexification.Carrier B) =
      RealComplexification.conj (u : RealComplexification.Carrier B) :=
  targetConjugationHom_eq_conj B _

def compatibleUnitPairEquiv :
    {z : (RealComplexification.Carrier B)ˣ × (RealComplexification.Carrier B)ˣ //
      z.2 = targetUnitConjugation B z.1} ≃ (RealComplexification.Carrier B)ˣ where
  toFun z := z.val.1
  invFun u := ⟨(u,targetUnitConjugation B u),rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl z.property.symm
  right_inv _ := rfl

end CodexAIGC.MixedHodge.ComplexDeligneTorus

