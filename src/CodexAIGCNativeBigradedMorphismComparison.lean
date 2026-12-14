import CodexAIGCNativeWeightMorphismComparison
import CodexAIGCRationalizedNativeBigradedExactness
import CodexAIGCFilteredGradedNaturality

/-! Twice-graded exactness for the genuine induced original-complex maps,
with the canonical comparison proved natural on quotient representatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {V U T : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]
  {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
  {J : RationalizedCoefficientMixedHodgeStructure R K e T}

omit [IsScalarTower R K ℝ] in
theorem nativeWeightGradedLinear_preserves_hodge
    (f : RationalizedCoefficientMixedHodgeMorphism H G) (n : ℤ) :
    (H.nativeGradedHodge n).Preserves (G.nativeGradedHodge n) (f.nativeWeightGradedLinear n) := by
  intro p
  rintro y ⟨x,hx,rfl⟩
  have hxe : H.nativeWeightGradedEquiv n x ∈ (H.fieldHodge.gradedPure n).hodge.step p :=
    (H.nativeWeightGradedEquiv_filtration n p).le ⟨x,hx,rfl⟩
  have hye := (f.fieldMorphism.gradedPureMorphism n).preserves p
    ⟨H.nativeWeightGradedEquiv n x,hxe,rfl⟩
  rw [filteredEquiv_step_eq_comap (G.nativeGradedHodge n)
    (G.fieldHodge.gradedPure n).hodge (G.nativeWeightGradedEquiv n)
    (G.nativeWeightGradedEquiv_filtration n) p]
  change G.nativeWeightGradedEquiv n (f.nativeWeightGradedLinear n x) ∈
    (G.fieldHodge.gradedPure n).hodge.step p
  rw [f.nativeWeightGradedLinear_comparison]
  exact hye

def nativeInducedBigradedLinear (f : RationalizedCoefficientMixedHodgeMorphism H G) (n p : ℤ) :
    (H.nativeGradedHodge n).Graded p →ₗ[ℂ] (G.nativeGradedHodge n).Graded p :=
  (H.nativeGradedHodge n).gradedLinear (G.nativeGradedHodge n)
    (f.nativeWeightGradedLinear n) (f.nativeWeightGradedLinear_preserves_hodge n) p

omit [IsScalarTower R K ℝ] in
theorem nativeInducedBigradedLinear_comparison
    (f : RationalizedCoefficientMixedHodgeMorphism H G) (n p : ℤ)
    (x : (H.nativeGradedHodge n).Graded p) :
    G.nativeDoubleGradedEquiv n p (f.nativeInducedBigradedLinear n p x) =
      f.fieldMorphism.bigradedLinear n p (H.nativeDoubleGradedEquiv n p x) :=
  filteredGradedEquiv_naturality (H.nativeGradedHodge n) (H.fieldHodge.gradedPure n).hodge
    (G.nativeGradedHodge n) (G.fieldHodge.gradedPure n).hodge
    (H.nativeWeightGradedEquiv n) (G.nativeWeightGradedEquiv n)
    (H.nativeWeightGradedEquiv_filtration n) (G.nativeWeightGradedEquiv_filtration n)
    (f.nativeWeightGradedLinear n) ((f.fieldMorphism.gradedLinear n).baseChange ℂ)
    (f.nativeWeightGradedLinear_preserves_hodge n) (f.fieldMorphism.gradedPureMorphism n).preserves
    (f.nativeWeightGradedLinear_comparison n) p x

omit [IsScalarTower R K ℝ] in
theorem nativeInducedBigradedLinear_eq (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (n p : ℤ) : f.nativeInducedBigradedLinear n p = f.nativeBigradedLinear n p := by
  apply LinearMap.ext
  intro x
  apply (G.nativeDoubleGradedEquiv n p).injective
  rw [f.nativeInducedBigradedLinear_comparison,f.nativeBigradedLinear_comparison]

theorem nativeInducedBigradedLinear_exact
    (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (g : RationalizedCoefficientMixedHodgeMorphism G J)
    (he : Function.Exact f.linear g.linear) (n p : ℤ) :
    Function.Exact (f.nativeInducedBigradedLinear n p) (g.nativeInducedBigradedLinear n p) := by
  rw [f.nativeInducedBigradedLinear_eq,g.nativeInducedBigradedLinear_eq]
  exact f.nativeBigradedLinear_exact g he n p

end CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
