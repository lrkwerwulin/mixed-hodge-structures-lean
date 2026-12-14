import CodexAIGCGradedExactness
import CodexAIGCHodgeEulerPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Additivity of actual Hodge dimensions and the Euler polynomial. -/
noncomputable section

namespace CodexAIGC.MixedHodge

section LinearAlgebra

variable {K V U T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T]

theorem numeratorMap_exact (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) (P : Submodule K V) (Q : Submodule K U)
    (R : Submodule K T) (hf : ∀ x, x ∈ P → f x ∈ Q)
    (hg : ∀ x, x ∈ Q → g x ∈ R)
    (hs : CodexAIGC.FilteredLinearMap.Strict f P Q) :
    Function.Exact (numeratorMap P Q f hf) (numeratorMap Q R g hg) := by
  intro y
  constructor
  · intro hy
    have hgy : g (y : U) = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := (he _).mp hgy
    obtain ⟨z, hz, hfz⟩ := hs.lift ⟨x, hx⟩ y.property
    exact ⟨⟨z, hz⟩, Subtype.ext hfz⟩
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    exact he.apply_apply_eq_zero x

theorem numeratorMap_injective (f : V →ₗ[K] U) (P : Submodule K V)
    (Q : Submodule K U) (hf : ∀ x, x ∈ P → f x ∈ Q)
    (hi : Function.Injective f) : Function.Injective (numeratorMap P Q f hf) := by
  intro x y h
  exact Subtype.ext (hi (congrArg Subtype.val h))

theorem numeratorMap_surjective (f : V →ₗ[K] U) (P : Submodule K V)
    (Q : Submodule K U) (hf : ∀ x, x ∈ P → f x ∈ Q)
    (hi : Function.Surjective f) (hs : CodexAIGC.FilteredLinearMap.Strict f P Q) :
    Function.Surjective (numeratorMap P Q f hf) := by
  intro y
  obtain ⟨x, hx, he⟩ := hs.lift (hi y) y.property
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem finrank_shortExact [FiniteDimensional K U] (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g) :
    Module.finrank K U = Module.finrank K V + Module.finrank K T := by
  have hr : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hs
  have hk : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp he
  have hdim := g.finrank_range_add_finrank_ker
  rw [hr, finrank_top, hk, LinearMap.finrank_range_of_inj hi] at hdim
  simpa only [add_comm] using hdim.symm

end LinearAlgebra

theorem complexification_injective {V U : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
    (f : V →ₗ[ℚ] U) (hi : Function.Injective f) :
    Function.Injective (f.baseChange ℂ) := by
  simpa only [LinearMap.baseChange_eq_ltensor] using
    Module.Flat.lTensor_preserves_injective_linearMap f hi

theorem complexification_surjective {V U : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
    (f : V →ₗ[ℚ] U) (hs : Function.Surjective f) :
    Function.Surjective (f.baseChange ℂ) := by
  simpa only [LinearMap.baseChange_eq_ltensor] using LinearMap.lTensor_surjective ℂ hs

namespace PureHodgeMorphism

variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
  {k : ℤ} {H : PureHodgeStructure V k} {H' : PureHodgeStructure U k}
  {H'' : PureHodgeStructure T k}

def componentLinear (f : PureHodgeMorphism H H') (p q : ℤ) :
    H.component p q →ₗ[ℂ] H'.component p q :=
  numeratorMap _ _ (f.linear.baseChange ℂ) (fun _ hx => f.preserves_component p q hx)

theorem componentLinear_exact (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear) (p q : ℤ) :
    Function.Exact (f.componentLinear p q) (g.componentLinear p q) :=
  numeratorMap_exact _ _ (complexification_exact f.linear g.linear he) _ _ _
    _ _ (f.strict_component p q)

theorem componentLinear_injective (f : PureHodgeMorphism H H')
    (hi : Function.Injective f.linear) (p q : ℤ) :
    Function.Injective (f.componentLinear p q) :=
  numeratorMap_injective _ _ _ _ (complexification_injective f.linear hi)

theorem componentLinear_surjective (f : PureHodgeMorphism H H')
    (hs : Function.Surjective f.linear) (p q : ℤ) :
    Function.Surjective (f.componentLinear p q) :=
  numeratorMap_surjective _ _ _ _ (complexification_surjective f.linear hs)
    (f.strict_component p q)

theorem hodgeNumber_additive (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) (p q : ℤ) :
    H'.hodgeNumber p q = H.hodgeNumber p q + H''.hodgeNumber p q :=
  finrank_shortExact (f.componentLinear p q) (g.componentLinear p q)
    (f.componentLinear_exact g he p q) (f.componentLinear_injective hi p q)
    (g.componentLinear_surjective hs p q)

end PureHodgeMorphism

namespace MixedHodgeMorphism

variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
  {H : MixedHodgeStructure V} {H' : MixedHodgeStructure U}
  {H'' : MixedHodgeStructure T}

theorem gradedLinear_injective (f : MixedHodgeMorphism H H')
    (hi : Function.Injective f.linear) (n : ℤ) : Function.Injective (f.gradedLinear n) :=
  gradedMap_injective f.linear _ _ _ _ _ _ hi (f.strict_weight_step (n - 1))

theorem gradedLinear_surjective (f : MixedHodgeMorphism H H')
    (hs : Function.Surjective f.linear) (n : ℤ) : Function.Surjective (f.gradedLinear n) :=
  gradedMap_surjective f.linear _ _ _ _ _ _ hs (f.strict_weight_step n)

/-- Actual mixed Hodge dimensions are additive in a short exact sequence. -/
theorem hodgeNumber_additive (f : MixedHodgeMorphism H H')
    (g : MixedHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) (p q : ℤ) :
    H'.hodgeNumber p q = H.hodgeNumber p q + H''.hodgeNumber p q :=
  PureHodgeMorphism.hodgeNumber_additive (f.graded (p + q)) (g.graded (p + q))
    (f.gradedLinear_exact g he (p + q)) (f.gradedLinear_injective hi (p + q))
    (g.gradedLinear_surjective hs (p + q)) p q

/-- Additivity holds coefficient by coefficient for the actual Euler polynomial. -/
theorem hodgeEulerPolynomial_additive (f : MixedHodgeMorphism H H')
    (g : MixedHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) :
    H'.hodgeEulerPolynomial = H.hodgeEulerPolynomial + H''.hodgeEulerPolynomial := by
  apply Finsupp.ext
  rintro ⟨p, q⟩
  change H'.hodgeEulerPolynomial (p, q) =
    H.hodgeEulerPolynomial (p, q) + H''.hodgeEulerPolynomial (p, q)
  rw [H'.hodgeEulerPolynomial_apply, H.hodgeEulerPolynomial_apply,
    H''.hodgeEulerPolynomial_apply, f.hodgeNumber_additive g he hi hs, Nat.cast_add]

end MixedHodgeMorphism

end CodexAIGC.MixedHodge
