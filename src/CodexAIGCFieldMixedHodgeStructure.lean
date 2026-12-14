import CodexAIGCCoefficientHodgeMorphisms
import CodexAIGCGradedQuotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Definition 3.1 over any field embedded in the reals, with actual
complexified subspace quotients and the induced Hodge filtration.
This is the field part required by a general coefficient rationalization;
the original coefficient module is not replaced by its weight pieces. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {V U T : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]

def inducedFieldGradedHodge (W : IncreasingFiltration K V)
    (F : DecreasingFiltration ℂ (ℂ ⊗[K] V)) (n : ℤ) :
    DecreasingFiltration ℂ (ℂ ⊗[K] W.Graded n) :=
  (F.comap ((W.step n).subtype.baseChange ℂ)
    (Module.Flat.lTensor_preserves_injective_linearMap (M:=ℂ)
      (W.step n).subtype (W.step n).injective_subtype)).map
        ((W.gradedDenominator n).mkQ.baseChange ℂ)
        (LinearMap.baseChange_surjective ℂ (W.gradedDenominator n).mkQ_surjective)

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem inducedFieldGradedHodge_step (W : IncreasingFiltration K V)
    (F : DecreasingFiltration ℂ (ℂ ⊗[K] V)) (n p : ℤ) :
    (inducedFieldGradedHodge W F n).step p=
      ((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
        ((W.gradedDenominator n).mkQ.baseChange ℂ) := rfl

def inducedRealFieldGradedHodge (W : IncreasingFiltration K V)
    (F : DecreasingFiltration ℂ (ℂ ⊗[K] V)) (n : ℤ) :
    DecreasingFiltration ℂ
      (RealComplexification.Carrier (CoefficientRealification.Carrier K (W.Graded n))) :=
  (inducedFieldGradedHodge W F n).comap CoefficientRealification.complexEquiv.toLinearMap
    CoefficientRealification.complexEquiv.injective

structure FieldMixedHodgeStructure (K V : Type*) [Field K] [Algebra K ℝ]
    [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] where
  weight : IncreasingFiltration K V
  hodge : DecreasingFiltration ℂ (ℂ ⊗[K] V)
  graded_pure : ∀ n : ℤ,IsRealPure n (inducedRealFieldGradedHodge weight hodge n)

namespace FieldMixedHodgeStructure
variable [FiniteDimensional K V]

def gradedRealPure (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    RealPureHodgeStructure (CoefficientRealification.Carrier K (H.weight.Graded n)) n where
  hodge := inducedRealFieldGradedHodge H.weight H.hodge n
  opposed := H.graded_pure n

def graded (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    CoefficientHodgeStructure K (H.weight.Graded n) where
  realHodge := RealHodgeStructure.ofPure (H.gradedRealPure n)

theorem graded_isWeight (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    (H.graded n).IsWeight n := RealHodgeStructure.ofPure_isWeight _

theorem graded_hodge_step (H : FieldMixedHodgeStructure K V) (n p : ℤ) :
    (H.graded n).hodge.step p=(inducedFieldGradedHodge H.weight H.hodge n).step p := by
  ext x
  change CoefficientRealification.complexEquiv.symm x∈
    (RealHodgeStructure.ofPure (H.gradedRealPure n)).hodge.step p ↔ _
  rw [RealHodgeStructure.ofPure_hodge_step]
  change CoefficientRealification.complexEquiv
    (CoefficientRealification.complexEquiv.symm x)∈
      (inducedFieldGradedHodge H.weight H.hodge n).step p ↔ _
  simp

end FieldMixedHodgeStructure

variable [FiniteDimensional K V] [FiniteDimensional K U] [FiniteDimensional K T]

structure FieldMixedHodgeMorphism (H : FieldMixedHodgeStructure K V)
    (G : FieldMixedHodgeStructure K U) where
  linear : V →ₗ[K] U
  weight_preserves : ∀ n : ℤ,(H.weight.step n).map linear ≤ G.weight.step n
  hodge_preserves : H.hodge.Preserves G.hodge (linear.baseChange ℂ)

namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U}

def id (H : FieldMixedHodgeStructure K V) : FieldMixedHodgeMorphism H H where
  linear := LinearMap.id
  weight_preserves := by intro n; simp
  hodge_preserves := by intro p; simp

def comp {J : FieldMixedHodgeStructure K T} (g : FieldMixedHodgeMorphism G J)
    (f : FieldMixedHodgeMorphism H G) : FieldMixedHodgeMorphism H J where
  linear := g.linear.comp f.linear
  weight_preserves := by
    intro n
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.weight_preserves n)).trans (g.weight_preserves n)
  hodge_preserves := by
    intro p
    rw [LinearMap.baseChange_comp,Submodule.map_comp]
    exact (Submodule.map_mono (f.hodge_preserves p)).trans (g.hodge_preserves p)

def gradedLinear (f : FieldMixedHodgeMorphism H G) (n : ℤ) :
    H.weight.Graded n →ₗ[K] G.weight.Graded n :=
  gradedMap (H.weight.step n) (H.weight.step (n-1))
    (G.weight.step n) (G.weight.step (n-1)) f.linear
    (fun x hx => f.weight_preserves n ⟨x,hx,rfl⟩)
    (fun x hx => f.weight_preserves (n-1) ⟨x,hx,rfl⟩)

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge
