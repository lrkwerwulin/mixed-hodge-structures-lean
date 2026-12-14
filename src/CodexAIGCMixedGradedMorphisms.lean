import CodexAIGCMixedHodge

/-! Induced pure morphisms on the actual weight graded pieces. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open scoped TensorProduct
open Complexification

section Naturality
variable {V U : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]

/-- Restriction of an ambient map commutes with the scalar-extended embeddings. -/
theorem complexNumeratorMap_naturality (P : Submodule ℚ V) (P' : Submodule ℚ U)
    (f : V →ₗ[ℚ] U) (hP : ∀ x, x ∈ P → f x ∈ P') :
    (P'.subtype.baseChange ℂ).comp ((numeratorMap P P' f hP).baseChange ℂ) =
      (f.baseChange ℂ).comp (P.subtype.baseChange ℂ) := by
  ext
  rfl

/-- Scalar extension of the induced quotient map commutes with the quotient projections. -/
theorem complexGradedMap_naturality (P Q : Submodule ℚ V) (P' Q' : Submodule ℚ U)
    (f : V →ₗ[ℚ] U) (hP : ∀ x, x ∈ P → f x ∈ P')
    (hQ : ∀ x, x ∈ Q → f x ∈ Q') :
    ((gradedMap P Q P' Q' f hP hQ).baseChange ℂ).comp
        (complexGradedProjection P Q) =
      (complexGradedProjection P' Q').comp ((numeratorMap P P' f hP).baseChange ℂ) := by
  ext
  rfl

end Naturality

variable {V V' V'' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup V''] [Module ℚ V''] [FiniteDimensional ℚ V'']
theorem pureHodgeMorphism_ext {k : ℤ} {A : PureHodgeStructure V k}
    {B : PureHodgeStructure V' k} {f g : PureHodgeMorphism A B}
    (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

namespace MixedHodgeMorphism
variable {H : MixedHodgeStructure V} {H' : MixedHodgeStructure V'}
  {H'' : MixedHodgeStructure V''}

/-- Preservation descends from the ambient Hodge filtration to the actual graded quotient. -/
theorem gradedLinear_preserves (f : MixedHodgeMorphism H H') (n : ℤ) :
    (H.graded n).hodge.Preserves (H'.graded n).hodge
      ((f.gradedLinear n).baseChange ℂ) := by
  intro p
  change (((H.hodge.step p).comap ((H.weight.step n).subtype.baseChange ℂ)).map
      (complexGradedProjection (H.weight.step n) (H.weight.step (n - 1)))).map
      ((f.gradedLinear n).baseChange ℂ) ≤
    ((H'.hodge.step p).comap ((H'.weight.step n).subtype.baseChange ℂ)).map
      (complexGradedProjection (H'.weight.step n) (H'.weight.step (n - 1)))
  rintro z ⟨x, ⟨y, hy, rfl⟩, rfl⟩
  let hP := fun x hx => f.weight_preserves n ⟨x, hx, rfl⟩
  let hQ := fun x hx => f.weight_preserves (n - 1) ⟨x, hx, rfl⟩
  refine ⟨(numeratorMap (H.weight.step n) (H'.weight.step n) f.linear hP).baseChange ℂ y,
    ?_, ?_⟩
  · change ((H'.weight.step n).subtype.baseChange ℂ)
      (((numeratorMap (H.weight.step n) (H'.weight.step n) f.linear hP).baseChange ℂ) y)
      ∈ H'.hodge.step p
    rw [← LinearMap.comp_apply, complexNumeratorMap_naturality, LinearMap.comp_apply]
    exact f.hodge_preserves p ⟨_, hy, rfl⟩
  · exact (congrArg (fun l => l y)
      (complexGradedMap_naturality (H.weight.step n) (H.weight.step (n - 1))
        (H'.weight.step n) (H'.weight.step (n - 1)) f.linear hP hQ)).symm

/-- A mixed Hodge morphism induces a pure Hodge morphism on each weight graded piece. -/
def graded (f : MixedHodgeMorphism H H') (n : ℤ) :
    PureHodgeMorphism (H.graded n) (H'.graded n) where
  linear := f.gradedLinear n
  preserves := f.gradedLinear_preserves n

@[simp] theorem gradedLinear_id (H : MixedHodgeStructure V) (n : ℤ) :
    (id H).gradedLinear n = LinearMap.id := by
  ext
  rfl

@[simp] theorem gradedLinear_comp (g : MixedHodgeMorphism H' H'')
    (f : MixedHodgeMorphism H H') (n : ℤ) :
    (g.comp f).gradedLinear n = (g.gradedLinear n).comp (f.gradedLinear n) := by
  ext
  rfl

@[simp] theorem graded_id (H : MixedHodgeStructure V) (n : ℤ) :
    (id H).graded n = PureHodgeMorphism.id (H.graded n) := by
  apply pureHodgeMorphism_ext
  exact gradedLinear_id H n

@[simp] theorem graded_comp (g : MixedHodgeMorphism H' H'')
    (f : MixedHodgeMorphism H H') (n : ℤ) :
    (g.comp f).graded n = (g.graded n).comp (f.graded n) := by
  apply pureHodgeMorphism_ext
  exact gradedLinear_comp g f n

end MixedHodgeMorphism
end CodexAIGC.MixedHodge

