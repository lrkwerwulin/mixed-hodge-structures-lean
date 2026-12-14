import CodexAIGCPureToMixed

/-!
# Integral carriers retained alongside rational Hodge structures

The original finite type integer module is retained, including its torsion.
The weight filtration is on its rationalization. Nothing asserts that the
canonical map from the integer module into its rationalization is injective.
-/

noncomputable section
open scoped TensorProduct

namespace CodexAIGC.MixedHodge

abbrev Rationalization (L : Type*) [AddCommGroup L] [Module ℤ L] := ℚ ⊗[ℤ] L

variable {L L' L'' : Type*}
  [AddCommGroup L] [Module ℤ L] [Module.Finite ℤ L]
  [AddCommGroup L'] [Module ℤ L'] [Module.Finite ℤ L']
  [AddCommGroup L''] [Module ℤ L''] [Module.Finite ℤ L'']

/-- The iterated complexification is canonically the complexification of the integral module. -/
def integralComplexificationEquiv :
    Complexification.Carrier (Rationalization L) ≃ₗ[ℂ] (ℂ ⊗[ℤ] L) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ L

omit [Module.Finite ℤ L] in
@[simp] theorem integralComplexificationEquiv_tmul (z : ℂ) (r : ℚ) (x : L) :
    integralComplexificationEquiv (z ⊗ₜ[ℚ] (r ⊗ₜ[ℤ] x)) = (r • z) ⊗ₜ[ℤ] x := rfl

structure IntegralPureHodgeStructure (L : Type*) [AddCommGroup L] [Module ℤ L]
    [Module.Finite ℤ L] (k : ℤ) where
  rational : PureHodgeStructure (Rationalization L) k

structure IntegralMixedHodgeStructure (L : Type*) [AddCommGroup L] [Module ℤ L]
    [Module.Finite ℤ L] where
  rational : MixedHodgeStructure (Rationalization L)

def IntegralPureHodgeStructure.toMixed {k : ℤ} (H : IntegralPureHodgeStructure L k) :
    IntegralMixedHodgeStructure L := ⟨H.rational.toMixed⟩

/-- Integral maps retain their action on torsion, in addition to the rational filtrations. -/
structure IntegralMixedHodgeMorphism (H : IntegralMixedHodgeStructure L)
    (H' : IntegralMixedHodgeStructure L') where
  linear : L →ₗ[ℤ] L'
  weight_preserves : ∀ n : ℤ, (H.rational.weight.step n).map (linear.baseChange ℚ) ≤
    H'.rational.weight.step n
  hodge_preserves : H.rational.hodge.Preserves H'.rational.hodge
    ((linear.baseChange ℚ).baseChange ℂ)

namespace IntegralMixedHodgeMorphism

variable {H : IntegralMixedHodgeStructure L} {H' : IntegralMixedHodgeStructure L'}
  {H'' : IntegralMixedHodgeStructure L''}

def rational (f : IntegralMixedHodgeMorphism H H') :
    MixedHodgeMorphism H.rational H'.rational where
  linear := f.linear.baseChange ℚ
  weight_preserves := f.weight_preserves
  hodge_preserves := f.hodge_preserves

def id (H : IntegralMixedHodgeStructure L) : IntegralMixedHodgeMorphism H H where
  linear := LinearMap.id
  weight_preserves := by intro n; simp
  hodge_preserves := by
    rw [LinearMap.baseChange_id, LinearMap.baseChange_id]
    exact H.rational.hodge.preserves_id

def comp (g : IntegralMixedHodgeMorphism H' H'') (f : IntegralMixedHodgeMorphism H H') :
    IntegralMixedHodgeMorphism H H'' where
  linear := g.linear.comp f.linear
  weight_preserves := by
    intro n
    rw [LinearMap.baseChange_comp, Submodule.map_comp]
    exact (Submodule.map_mono (f.weight_preserves n)).trans (g.weight_preserves n)
  hodge_preserves := by
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    exact H.rational.hodge.preserves_comp H'.rational.hodge H''.rational.hodge _ _
      f.hodge_preserves g.hodge_preserves

@[simp] theorem rational_id (H : IntegralMixedHodgeStructure L) :
    (id H).rational.linear = (MixedHodgeMorphism.id H.rational).linear := by
  simp [id, rational, MixedHodgeMorphism.id]

@[simp] theorem rational_comp (g : IntegralMixedHodgeMorphism H' H'')
    (f : IntegralMixedHodgeMorphism H H') :
    (comp g f).rational.linear = (MixedHodgeMorphism.comp g.rational f.rational).linear := by
  simp [comp, rational, MixedHodgeMorphism.comp, LinearMap.baseChange_comp]

end IntegralMixedHodgeMorphism

end CodexAIGC.MixedHodge
