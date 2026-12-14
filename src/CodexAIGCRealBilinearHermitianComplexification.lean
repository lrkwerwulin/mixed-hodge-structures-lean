import CodexAIGCRealDescent
import CodexAIGCPolarization

/-! A genuinely symmetric positive real bilinear form induces a positive
Hermitian form on its actual complexification. The real and imaginary
decomposition supplies positivity for every complex vector. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RealBilinearComplexification
open RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def hermitian (B : LinearMap.BilinForm ℝ V) (x y : Carrier V) : ℂ :=
  B.baseChange ℂ x (conj y)

theorem hermitian_real_imaginary (B : LinearMap.BilinForm ℝ V) (x y : Carrier V) :
    hermitian B x y =
      ((B (realProjection x) (realProjection y) +
        B (imaginaryProjection x) (imaginaryProjection y) : ℝ) : ℂ) +
      Complex.I * ((B (imaginaryProjection x) (realProjection y) -
        B (realProjection x) (imaginaryProjection y) : ℝ) : ℂ) := by
  have h (a b c d : V) :
      hermitian B (realEmbedding V a + Complex.I • realEmbedding V b)
        (realEmbedding V c + Complex.I • realEmbedding V d) =
        ((B a c + B b d : ℝ) : ℂ) + Complex.I * ((B b c - B a d : ℝ) : ℂ) := by
    have hconj (c : ℂ) (z : Carrier V) : conj (c • z) = star c • conj z :=
      RealComplexification.conjLinear_smul c z
    simp [hermitian, realEmbedding_apply, LinearMap.BilinForm.baseChange_tmul,
      map_add, LinearMap.add_apply, Algebra.smul_def, hconj]
    ring_nf
    simp
  simpa only [real_imaginary_reconstruction] using
    h (realProjection x) (imaginaryProjection x) (realProjection y) (imaginaryProjection y)

theorem hermitian_symmetry (B : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, B x y = B y x) (x y : Carrier V) :
    hermitian B x y = star (hermitian B y x) := by
  rw [hermitian_real_imaginary, hermitian_real_imaginary]
  rw [hs (realProjection y) (realProjection x),
    hs (imaginaryProjection y) (imaginaryProjection x),
    hs (imaginaryProjection y) (realProjection x),
    hs (realProjection y) (imaginaryProjection x)]
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem hermitian_diagonal_re (B : LinearMap.BilinForm ℝ V) (x : Carrier V) :
    (hermitian B x x).re = B (realProjection x) (realProjection x) +
      B (imaginaryProjection x) (imaginaryProjection x) := by
  rw [hermitian_real_imaginary]
  simp

theorem hermitian_positive (B : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x : V, x ≠ 0 → 0 < B x x) :
    IsPositiveHermitian (hermitian B) := by
  refine ⟨hermitian_symmetry B hs, ?_⟩
  intro x hx
  rw [hermitian_diagonal_re]
  have hn (v : V) : 0 ≤ B v v := by
    by_cases hv : v = 0
    · subst v; simp
    · exact le_of_lt (hp v hv)
  have hparts : realProjection x ≠ 0 ∨ imaginaryProjection x ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    have he := real_imaginary_reconstruction x
    simpa only [h.1, h.2, map_zero, smul_zero, add_zero] using he.symm
  rcases hparts with hr | hi
  · exact add_pos_of_pos_of_nonneg (hp _ hr) (hn _)
  · exact add_pos_of_nonneg_of_pos (hn _) (hp _ hi)

end CodexAIGC.MixedHodge.RealBilinearComplexification
