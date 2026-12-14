import CodexAIGCCoefficientPureCriterion
import CodexAIGCRealMultiweightTorusNaturality
import CodexAIGCPolarization
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
namespace CoefficientHodgeStructure
/-- The source's Weil operator on the actual coefficient complexification. -/
def weilEquiv (H : CoefficientHodgeStructure R V) : (ℂ ⊗[R] V) ≃ₗ[ℂ] (ℂ ⊗[R] V) :=
  (CoefficientRealification.complexEquiv.symm.trans
    (H.realHodge.realWeilEquiv.baseChange ℝ ℂ _ _)).trans
      CoefficientRealification.complexEquiv
end CoefficientHodgeStructure
def coefficientWeilHermitian (H : CoefficientHodgeStructure R V)
    (Q : LinearMap.BilinForm R V) (x y : ℂ ⊗[R] V) : ℂ :=
  Q.baseChange ℂ (H.weilEquiv x) (CoefficientRealification.conj y)
/-- Definition 2.9 on the original finite module. No perfect pairing or torsion-free
condition is imposed: positivity concerns its actual complexification. -/
structure CoefficientPolarization (H : CoefficientHodgeStructure R V) (k : ℤ)
    (hk : H.IsWeight k) where
  form : LinearMap.BilinForm R V
  parity_symmetry : ∀ x y, form x y = (-1 : R) ^ k.natAbs * form y x
  hodge_orthogonal : ∀ p,
    (H.hodge.step p).orthogonalBilin (form.baseChange ℂ) = H.hodge.step (k-p+1)
  positive_hermitian : IsPositiveHermitian (coefficientWeilHermitian H form)
namespace CoefficientPolarization
variable {H : CoefficientHodgeStructure R V} {k : ℤ} {hk : H.IsWeight k}
theorem complexForm_separatingLeft (P : CoefficientPolarization H k hk) :
    (P.form.baseChange ℂ).SeparatingLeft := by
  intro x hx
  by_contra hn
  let z := H.weilEquiv.symm x
  have hz : z ≠ 0 := by
    intro hzero
    have he := H.weilEquiv.apply_symm_apply x
    change H.weilEquiv z = x at he
    rw [hzero, map_zero] at he
    exact hn he.symm
  have he : H.weilEquiv z = x := H.weilEquiv.apply_symm_apply x
  have hvalue : coefficientWeilHermitian H P.form z z = 0 := by
    unfold coefficientWeilHermitian
    rw [he]
    exact hx _
  have hp := P.positive_hermitian.2 z hz
  rw [hvalue] at hp
  simp at hp
end CoefficientPolarization
end CodexAIGC.MixedHodge