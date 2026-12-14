import CodexAIGCCoefficientHodgeStructure
import CodexAIGCRealPureMorphisms

/-! The coefficient-module morphism condition equals the original condition
on C tensor_R V, under the actual canonical scalar-extension comparison. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Type*} [CommRing R] [Algebra R ℝ]
  [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

omit [Module.Finite R V] [Module.Finite R U] in
theorem CoefficientRealification.complexEquiv_symm_naturality (f : V →ₗ[R] U)
    (x : ℂ ⊗[R] V) :
    CoefficientRealification.complexEquiv.symm (f.baseChange ℂ x)=
      (f.baseChange ℝ).baseChange ℂ (CoefficientRealification.complexEquiv.symm x) := by
  apply CoefficientRealification.complexEquiv.injective
  rw [CoefficientRealification.complexEquiv_naturality]
  simp

namespace CoefficientHodgeMorphism
variable {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}

theorem preserves_iff_component_map_le (f : V →ₗ[R] U) :
    (∀ i : ℤ × ℤ,(H.realHodge.component i).map
      ((f.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i) ↔
      ∀ i : ℤ × ℤ,(H.component i).map (f.baseChange ℂ) ≤ G.component i := by
  constructor
  · intro h i
    rintro y ⟨x,hx,rfl⟩
    change CoefficientRealification.complexEquiv.symm (f.baseChange ℂ x)∈
      G.realHodge.component i
    rw [CoefficientRealification.complexEquiv_symm_naturality]
    exact h i ⟨CoefficientRealification.complexEquiv.symm x,hx,rfl⟩
  · intro h i
    rintro y ⟨x,hx,rfl⟩
    have hc : CoefficientRealification.complexEquiv x∈H.component i := by
      change CoefficientRealification.complexEquiv.symm
        (CoefficientRealification.complexEquiv x)∈H.realHodge.component i
      simpa using hx
    have he := h i ⟨CoefficientRealification.complexEquiv x,hc,rfl⟩
    change CoefficientRealification.complexEquiv.symm
      (f.baseChange ℂ (CoefficientRealification.complexEquiv x))∈G.realHodge.component i at he
    rw [CoefficientRealification.complexEquiv_symm_naturality] at he
    simpa using he

theorem component_map_le (f : CoefficientHodgeMorphism H G) (i : ℤ × ℤ) :
    (H.component i).map (f.linear.baseChange ℂ) ≤ G.component i :=
  (preserves_iff_component_map_le f.linear).mp f.preserves i

def ofComponentMap (f : V →ₗ[R] U)
    (hf : ∀ i : ℤ × ℤ,(H.component i).map (f.baseChange ℂ) ≤ G.component i) :
    CoefficientHodgeMorphism H G where
  linear := f
  preserves := (preserves_iff_component_map_le f).mpr hf

theorem preserves_hodge (f : CoefficientHodgeMorphism H G) :
    H.hodge.Preserves G.hodge (f.linear.baseChange ℂ) := by
  intro p
  rintro y ⟨x,hx,rfl⟩
  change CoefficientRealification.complexEquiv.symm (f.linear.baseChange ℂ x)∈
    G.realHodge.hodge.step p
  rw [CoefficientRealification.complexEquiv_symm_naturality]
  exact f.realify.preserves_hodge p
    ⟨CoefficientRealification.complexEquiv.symm x,hx,rfl⟩

end CoefficientHodgeMorphism
end CodexAIGC.MixedHodge
