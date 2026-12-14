import CodexAIGCFieldMixedGradedMorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-! The general coefficient module is retained, with its weight filtration
on a coefficient-field rationalization. The explicit algebra equivalence
identifies this field with the actual R tensor_Z Q of Definition 3.1.
No splitting, strictness or torsion-free condition is a definition field. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable (R : Subring ℝ) [IsNoetherianRing R]
  (K : Type*) [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ]
  (e : K ≃ₐ[R] R ⊗[ℤ] ℚ)

structure RationalizedCoefficientMixedHodgeStructure (e : K ≃ₐ[R] R ⊗[ℤ] ℚ) (V : Type*)
    [AddCommGroup V] [Module R V] [Module.Finite R V] where
  fieldHodge : FieldMixedHodgeStructure K (K ⊗[R] V)

variable {R K e} {V U T : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]

def coefficientFieldComplexEquiv :
    (ℂ ⊗[K] (K ⊗[R] V)) ≃ₗ[ℂ] ℂ ⊗[R] V :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ V

omit [IsNoetherianRing R] [Module.Finite R V] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem coefficientFieldComplexEquiv_tmul (z : ℂ) (a : K) (v : V) :
    coefficientFieldComplexEquiv (z ⊗ₜ[K] (a ⊗ₜ[R] v))=(a • z) ⊗ₜ[R] v := rfl

namespace RationalizedCoefficientMixedHodgeStructure

def weight (H : RationalizedCoefficientMixedHodgeStructure R K e V) :
    IncreasingFiltration K (K ⊗[R] V) := H.fieldHodge.weight

def hodge (H : RationalizedCoefficientMixedHodgeStructure R K e V) :
    DecreasingFiltration ℂ (ℂ ⊗[R] V) :=
  H.fieldHodge.hodge.comap coefficientFieldComplexEquiv.symm.toLinearMap
    coefficientFieldComplexEquiv.symm.injective

end RationalizedCoefficientMixedHodgeStructure

structure RationalizedCoefficientMixedHodgeMorphism
    (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) where
  linear : V →ₗ[R] U
  weight_preserves : ∀ n : ℤ,(H.weight.step n).map (linear.baseChange K) ≤ G.weight.step n
  hodge_preserves : H.fieldHodge.hodge.Preserves G.fieldHodge.hodge
    ((linear.baseChange K).baseChange ℂ)

namespace RationalizedCoefficientMixedHodgeMorphism
variable {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}

def fieldMorphism (f : RationalizedCoefficientMixedHodgeMorphism H G) :
    FieldMixedHodgeMorphism H.fieldHodge G.fieldHodge where
  linear := f.linear.baseChange K
  weight_preserves := f.weight_preserves
  hodge_preserves := f.hodge_preserves

def id (H : RationalizedCoefficientMixedHodgeStructure R K e V) :
    RationalizedCoefficientMixedHodgeMorphism H H where
  linear := LinearMap.id
  weight_preserves := by intro n; simp
  hodge_preserves := by intro p; simp

def comp {J : RationalizedCoefficientMixedHodgeStructure R K e T}
    (g : RationalizedCoefficientMixedHodgeMorphism G J)
    (f : RationalizedCoefficientMixedHodgeMorphism H G) :
    RationalizedCoefficientMixedHodgeMorphism H J where
  linear := g.linear.comp f.linear
  weight_preserves := by
    intro n
    rw [LinearMap.baseChange_comp,Submodule.map_comp]
    exact (Submodule.map_mono (f.weight_preserves n)).trans (g.weight_preserves n)
  hodge_preserves := by
    intro p
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,Submodule.map_comp]
    exact (Submodule.map_mono (f.hodge_preserves p)).trans (g.hodge_preserves p)

end RationalizedCoefficientMixedHodgeMorphism
end CodexAIGC.MixedHodge
