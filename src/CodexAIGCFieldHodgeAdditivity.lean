import CodexAIGCFieldGradedExactness
import CodexAIGCFieldMixedHodgeNumberComparison
import CodexAIGCHodgeAdditivity

/-! Additivity of actual Hodge dimensions over arbitrary real coefficient
fields, from exact maps of the actual component subspaces. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

namespace FieldPureHodgeMorphism
variable {V U T : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  {k : ℤ} {H : FieldPureHodgeStructure K V k} {G : FieldPureHodgeStructure K U k}
  {J : FieldPureHodgeStructure K T k}

def componentLinear (f : FieldPureHodgeMorphism H G) (p q : ℤ) :
    H.component p q →ₗ[ℂ] G.component p q :=
  numeratorMap _ _ (f.linear.baseChange ℂ) (fun _ hx => f.preserves_component p q hx)

theorem componentLinear_exact (f : FieldPureHodgeMorphism H G)
    (g : FieldPureHodgeMorphism G J) (he : Function.Exact f.linear g.linear) (p q : ℤ) :
    Function.Exact (f.componentLinear p q) (g.componentLinear p q) :=
  numeratorMap_exact _ _ (field_complexification_exact f.linear g.linear he) _ _ _
    _ _ (f.strict_component p q)

theorem componentLinear_injective (f : FieldPureHodgeMorphism H G)
    (hi : Function.Injective f.linear) (p q : ℤ) :
    Function.Injective (f.componentLinear p q) :=
  numeratorMap_injective _ _ _ _
    (Module.Flat.lTensor_preserves_injective_linearMap (M:=ℂ) f.linear hi)

theorem componentLinear_surjective (f : FieldPureHodgeMorphism H G)
    (hs : Function.Surjective f.linear) (p q : ℤ) :
    Function.Surjective (f.componentLinear p q) :=
  numeratorMap_surjective _ _ _ _ (LinearMap.lTensor_surjective ℂ hs)
    (f.strict_component p q)

theorem component_finrank_additive (f : FieldPureHodgeMorphism H G)
    (g : FieldPureHodgeMorphism G J) (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) (p q : ℤ) :
    Module.finrank ℂ (G.component p q)=Module.finrank ℂ (H.component p q)+
      Module.finrank ℂ (J.component p q) :=
  finrank_shortExact (f.componentLinear p q) (g.componentLinear p q)
    (f.componentLinear_exact g he p q) (f.componentLinear_injective hi p q)
    (g.componentLinear_surjective hs p q)

end FieldPureHodgeMorphism

namespace FieldMixedHodgeMorphism
variable {V U T : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U}
  {J : FieldMixedHodgeStructure K T}

theorem gradedLinear_injective (f : FieldMixedHodgeMorphism H G)
    (hi : Function.Injective f.linear) (n : ℤ) : Function.Injective (f.gradedLinear n) :=
  gradedMap_injective f.linear _ _ _ _ _ _ hi (f.strict_weight_step (n-1))

theorem gradedLinear_surjective (f : FieldMixedHodgeMorphism H G)
    (hs : Function.Surjective f.linear) (n : ℤ) : Function.Surjective (f.gradedLinear n) :=
  gradedMap_surjective f.linear _ _ _ _ _ _ hs (f.strict_weight_step n)

theorem hodgeNumber_additive (f : FieldMixedHodgeMorphism H G)
    (g : FieldMixedHodgeMorphism G J) (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) (p q : ℤ) :
    G.hodgeNumber p q=H.hodgeNumber p q+J.hodgeNumber p q := by
  rw [G.hodgeNumber_eq_component_finrank,H.hodgeNumber_eq_component_finrank,
    J.hodgeNumber_eq_component_finrank]
  exact FieldPureHodgeMorphism.component_finrank_additive
    (f.gradedPureMorphism (p+q)) (g.gradedPureMorphism (p+q))
    (f.gradedLinear_exact g he (p+q)) (f.gradedLinear_injective hi (p+q))
    (g.gradedLinear_surjective hs (p+q)) p q

theorem hodgeEulerPolynomial_additive (f : FieldMixedHodgeMorphism H G)
    (g : FieldMixedHodgeMorphism G J) (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) :
    G.hodgeEulerPolynomial=H.hodgeEulerPolynomial+J.hodgeEulerPolynomial := by
  apply Finsupp.ext
  rintro ⟨p,q⟩
  change G.hodgeEulerPolynomial (p,q)=H.hodgeEulerPolynomial (p,q)+J.hodgeEulerPolynomial (p,q)
  rw [G.hodgeEulerPolynomial_apply,H.hodgeEulerPolynomial_apply,J.hodgeEulerPolynomial_apply,
    f.hodgeNumber_additive g he hi hs,Nat.cast_add]

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge
