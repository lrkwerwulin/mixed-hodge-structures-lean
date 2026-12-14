import CodexAIGCRationalizedCoefficientMixed

/-! Coefficient mixed morphisms have the original complexified-module
filtration condition and induce actual pure morphisms on weight grades. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K] [Algebra K ℂ]
  [IsScalarTower R K ℂ]
  {V U : Type*} [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

theorem coefficientFieldComplexEquiv_naturality (f : V →ₗ[R] U)
    (x : ℂ ⊗[K] (K ⊗[R] V)) :
    coefficientFieldComplexEquiv ((f.baseChange K).baseChange ℂ x)=
      f.baseChange ℂ (coefficientFieldComplexEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [TensorProduct.tmul_add,map_add,hv,hw]
    | tmul a v => simp

theorem coefficientFieldComplexEquiv_symm_naturality (f : V →ₗ[R] U)
    (x : ℂ ⊗[R] V) :
    coefficientFieldComplexEquiv.symm (f.baseChange ℂ x)=
      (f.baseChange K).baseChange ℂ (coefficientFieldComplexEquiv.symm x) := by
  apply coefficientFieldComplexEquiv.injective
  rw [coefficientFieldComplexEquiv_naturality]
  simp

variable [Algebra K ℝ] [IsScalarTower K ℝ ℂ]
  [Module.Finite R V] [Module.Finite R U]
  {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}

namespace RationalizedCoefficientMixedHodgeMorphism
variable {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}

theorem hodge_preserves_iff_direct (f : V →ₗ[R] U) :
    H.fieldHodge.hodge.Preserves G.fieldHodge.hodge ((f.baseChange K).baseChange ℂ) ↔
      H.hodge.Preserves G.hodge (f.baseChange ℂ) := by
  constructor
  · intro hf p
    rintro y ⟨x,hx,rfl⟩
    change coefficientFieldComplexEquiv.symm (f.baseChange ℂ x)∈G.fieldHodge.hodge.step p
    rw [coefficientFieldComplexEquiv_symm_naturality]
    exact hf p ⟨coefficientFieldComplexEquiv.symm x,hx,rfl⟩
  · intro hf p
    rintro y ⟨x,hx,rfl⟩
    have hc : coefficientFieldComplexEquiv x∈H.hodge.step p := by
      change coefficientFieldComplexEquiv.symm (coefficientFieldComplexEquiv x)∈
        H.fieldHodge.hodge.step p
      simpa using hx
    have he := hf p ⟨coefficientFieldComplexEquiv x,hc,rfl⟩
    change coefficientFieldComplexEquiv.symm
      (f.baseChange ℂ (coefficientFieldComplexEquiv x))∈G.fieldHodge.hodge.step p at he
    rw [coefficientFieldComplexEquiv_symm_naturality] at he
    simpa using he

theorem preserves_hodge (f : RationalizedCoefficientMixedHodgeMorphism H G) :
    H.hodge.Preserves G.hodge (f.linear.baseChange ℂ) :=
  (hodge_preserves_iff_direct f.linear).mp f.hodge_preserves

def ofDirectFiltered (f : V →ₗ[R] U)
    (hw : ∀ n : ℤ,(H.weight.step n).map (f.baseChange K) ≤ G.weight.step n)
    (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ)) :
    RationalizedCoefficientMixedHodgeMorphism H G where
  linear := f
  weight_preserves := hw
  hodge_preserves := (hodge_preserves_iff_direct f).mpr hf

def graded (f : RationalizedCoefficientMixedHodgeMorphism H G) (n : ℤ) :
    CoefficientHodgeMorphism (H.fieldHodge.graded n) (G.fieldHodge.graded n) :=
  f.fieldMorphism.graded n

end RationalizedCoefficientMixedHodgeMorphism
end CodexAIGC.MixedHodge
