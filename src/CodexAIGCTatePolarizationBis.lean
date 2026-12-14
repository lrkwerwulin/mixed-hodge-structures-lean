import CodexAIGCTateMorphismCoefficientForm
import CodexAIGCTatePolarizationRealPositivity
import CodexAIGCCoefficientPolarizationConstruction

/-! Definition 2.9(bis) on the actual embedded coefficient Tate lattice,
equivalent to the original coefficient bilinear polarization. Orthogonal
complement equality and native complex positivity in the reverse direction
are derived from the actual Hodge morphism and real positive definite form. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.TateComplexLattice
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  (hR : Function.Injective (algebraMap R ℂ))
  (H : CoefficientHodgeStructure R V) (k : ℤ) (hk : H.IsWeight k)

structure PolarizationBis where
  pairing : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k))
  parity_symmetry : ∀ x y : V, pairing.linear (x ⊗ₜ[R] y) =
    ((-1 : R)^k.natAbs) • pairing.linear (y ⊗ₜ[R] x)
  real_symmetry : ∀ x y : ℝ ⊗[R] V,
    CoefficientPolarization.realWeilBilinear H (coefficientFormOfMorphism hR k pairing) x y =
      CoefficientPolarization.realWeilBilinear H (coefficientFormOfMorphism hR k pairing) y x
  real_positive : ∀ x : ℝ ⊗[R] V, x ≠ 0 →
    0 < CoefficientPolarization.realWeilBilinear H (coefficientFormOfMorphism hR k pairing) x x

namespace PolarizationBis
variable {hR H k hk}

def ofOriginal (P : CoefficientPolarization H k hk) : PolarizationBis hR H k where
  pairing := pairingHodgeMorphism hR k P
  parity_symmetry := by
    intro x y
    exact normalizedPairing_polarization_symmetry hR P x y
  real_symmetry := by
    intro x y
    rw [coefficientFormOfMorphism_pairing]
    exact realWeilForm_symmetric P x y
  real_positive := by
    intro x hx
    rw [coefficientFormOfMorphism_pairing]
    exact realWeilForm_positive P x hx

def toOriginal (S : PolarizationBis hR H k) : CoefficientPolarization H k hk :=
  CoefficientPolarization.ofPositiveOrthogonal H k hk (coefficientFormOfMorphism hR k S.pairing)
    (coefficientFormOfMorphism_parity hR k S.pairing S.parity_symmetry)
    (coefficientFormOfMorphism_orthogonal_le hR k S.pairing)
    (CoefficientPolarization.coefficient_positive_of_real H _ S.real_symmetry S.real_positive)

@[simp] theorem toOriginal_form (S : PolarizationBis hR H k) :
    (S.toOriginal (hk := hk)).form = coefficientFormOfMorphism hR k S.pairing := rfl

private theorem original_ext (P Q : CoefficientPolarization H k hk) (h : P.form = Q.form) :
    P = Q := by
  cases P
  cases Q
  cases h
  rfl

omit [IsScalarTower R ℝ ℂ] in
private theorem bis_ext (P Q : PolarizationBis hR H k) (h : P.pairing = Q.pairing) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

@[simp] theorem toOriginal_ofOriginal (P : CoefficientPolarization H k hk) :
    (ofOriginal (hR := hR) P).toOriginal = P := by
  apply original_ext
  exact coefficientFormOfMorphism_pairing hR k P

@[simp] theorem ofOriginal_toOriginal (S : PolarizationBis hR H k) :
    ofOriginal (S.toOriginal (hk := hk)) = S := by
  apply bis_ext
  have hlin : (ofOriginal (S.toOriginal (hk := hk))).pairing.linear = S.pairing.linear :=
    normalizedTensorMap_coefficientForm hR k S.pairing
  generalize (ofOriginal (S.toOriginal (hk := hk))).pairing = f at hlin ⊢
  generalize S.pairing = g at hlin ⊢
  cases f
  cases g
  cases hlin
  rfl

def equivalence : CoefficientPolarization H k hk ≃ PolarizationBis hR H k where
  toFun := ofOriginal
  invFun := toOriginal
  left_inv := toOriginal_ofOriginal
  right_inv := ofOriginal_toOriginal

end PolarizationBis
end CodexAIGC.MixedHodge.TateComplexLattice
