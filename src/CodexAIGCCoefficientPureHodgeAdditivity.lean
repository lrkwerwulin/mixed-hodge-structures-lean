import CodexAIGCCoefficientPureGrothendieckGroup
import CodexAIGCCoefficientHodgeNumbers
import CodexAIGCHodgeAdditivity

/-! Additivity in the full coefficient Hodge category, including all real
weights and torsion. The component maps are the actual realified maps,
and their exactness is derived from flatness and component strictness. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {R : Type*} [CommRing R] [Algebra R ℝ]

namespace CoefficientHodgeMorphism
variable {V U T : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]
  {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}
  {J : CoefficientHodgeStructure R T}

def realComponentLinear (f : CoefficientHodgeMorphism H G) (i : ℤ × ℤ) :
    H.realHodge.component i →ₗ[ℂ] G.realHodge.component i :=
  numeratorMap _ _ ((f.linear.baseChange ℝ).baseChange ℂ)
    (fun _ hx => f.preserves i ⟨_, hx, rfl⟩)

variable [FaithfulSMul R ℝ]

theorem realComponentLinear_exact (f : CoefficientHodgeMorphism H G)
    (g : CoefficientHodgeMorphism G J) (he : Function.Exact f.linear g.linear)
    (i : ℤ × ℤ) : Function.Exact (f.realComponentLinear i) (g.realComponentLinear i) := by
  have hr := Coefficient.baseChange_exact (K := ℝ) he
  have hc : Function.Exact ((f.linear.baseChange ℝ).baseChange ℂ)
      ((g.linear.baseChange ℝ).baseChange ℂ) := Module.Flat.lTensor_exact ℂ hr
  exact numeratorMap_exact _ _ hc _ _ _ _ _ (f.realify.strict_component i)

theorem realComponentLinear_injective (f : CoefficientHodgeMorphism H G)
    (hi : Function.Injective f.linear) (i : ℤ × ℤ) :
    Function.Injective (f.realComponentLinear i) :=
  numeratorMap_injective _ _ _ _
    (Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
      (f.linear.baseChange ℝ) (Coefficient.baseChange_injective f.linear hi))

omit [FaithfulSMul R ℝ] in
theorem realComponentLinear_surjective (f : CoefficientHodgeMorphism H G)
    (hs : Function.Surjective f.linear) (i : ℤ × ℤ) :
    Function.Surjective (f.realComponentLinear i) :=
  numeratorMap_surjective _ _ _ _
    (LinearMap.lTensor_surjective ℂ (LinearMap.lTensor_surjective ℝ hs))
    (f.realify.strict_component i)

theorem hodgeNumber_additive (f : CoefficientHodgeMorphism H G)
    (g : CoefficientHodgeMorphism G J) (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) (p q : ℤ) :
    G.hodgeNumber p q = H.hodgeNumber p q + J.hodgeNumber p q :=
  finrank_shortExact (f.realComponentLinear (p,q)) (g.realComponentLinear (p,q))
    (f.realComponentLinear_exact g he (p,q))
    (f.realComponentLinear_injective hi (p,q)) (g.realComponentLinear_surjective hs (p,q))

theorem hodgePolynomial_additive (f : CoefficientHodgeMorphism H G)
    (g : CoefficientHodgeMorphism G J) (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) :
    G.hodgePolynomial = H.hodgePolynomial + J.hodgePolynomial := by
  apply Finsupp.ext
  rintro ⟨p,q⟩
  change G.hodgePolynomial (p,q) = H.hodgePolynomial (p,q) + J.hodgePolynomial (p,q)
  rw [G.hodgePolynomial_apply, H.hodgePolynomial_apply, J.hodgePolynomial_apply,
    f.hodgeNumber_additive g he hi hs, Nat.cast_add]

end CoefficientHodgeMorphism

namespace CoefficientHodgeCat
variable {X Y : CoefficientHodgeCat.{u} R}

theorem linear_bijective_of_iso (e : X ≅ Y) : Function.Bijective e.hom.linear := by
  have he := congrArg CoefficientHodgeMorphism.linear e.hom_inv_id
  have hf := congrArg CoefficientHodgeMorphism.linear e.inv_hom_id
  change e.inv.linear.comp e.hom.linear = LinearMap.id at he
  change e.hom.linear.comp e.inv.linear = LinearMap.id at hf
  exact ⟨Function.LeftInverse.injective (fun x => LinearMap.congr_fun he x),
    Function.RightInverse.surjective (fun x => LinearMap.congr_fun hf x)⟩

variable [FaithfulSMul R ℝ]

theorem hodgeNumber_iso (e : X ≅ Y) (p q : ℤ) :
    X.hodge.hodgeNumber p q = Y.hodge.hodgeNumber p q := by
  let f := e.hom.realComponentLinear (p,q)
  have hf : Function.Bijective f :=
    ⟨e.hom.realComponentLinear_injective (linear_bijective_of_iso e).1 (p,q),
      e.hom.realComponentLinear_surjective (linear_bijective_of_iso e).2 (p,q)⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

theorem hodgePolynomial_iso (e : X ≅ Y) : X.hodge.hodgePolynomial = Y.hodge.hodgePolynomial := by
  apply Finsupp.ext
  rintro ⟨p,q⟩
  rw [X.hodge.hodgePolynomial_apply, Y.hodge.hodgePolynomial_apply, hodgeNumber_iso e p q]

end CoefficientHodgeCat

namespace CoefficientPureGrothendieckGroup
variable (R) [FaithfulSMul R ℝ]

def hodgePolynomialInvariant : AdditiveInvariant.{u} R (AddMonoidAlgebra ℤ (ℤ × ℤ)) where
  value X := X.hodge.hodgePolynomial
  iso := CoefficientHodgeCat.hodgePolynomial_iso
  shortExact f g h := f.hodgePolynomial_additive g h.exact h.injective h.surjective

def hodgePolynomialHom : CoefficientPureGrothendieckGroup.{u} R →+
    AddMonoidAlgebra ℤ (ℤ × ℤ) := lift R (hodgePolynomialInvariant R)

@[simp] theorem hodgePolynomialHom_objectClass (X : CoefficientHodgeCat.{u} R) :
    hodgePolynomialHom R (objectClass R X) = X.hodge.hodgePolynomial := lift_objectClass R _ X

end CoefficientPureGrothendieckGroup
end CodexAIGC.MixedHodge
