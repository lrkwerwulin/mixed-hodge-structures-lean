import CodexAIGCTatePairingComplexification
import CodexAIGCCoefficientFieldPolarization

/-! The literal Tate-period-normalized Weil form is the original actual
polarization Hermitian form. Its positivity and parity are derived, rather
than added as hypotheses of the output pairing. Hodge-morphism compatibility
and the converse Definition 2.9(bis) equivalence are separate results. -/
noncomputable section
namespace CodexAIGC.MixedHodge.TateComplexLattice
open scoped TensorProduct
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  (hR : Function.Injective (algebraMap R ℂ))
  {H : CoefficientHodgeStructure R V} {k : ℤ} {hk : H.IsWeight k}

def normalizedWeilForm (Q : LinearMap.BilinForm R V) (x y : ℂ ⊗[R] V) : ℂ :=
  period k * complexPairing hR k Q (H.weilEquiv x) (CoefficientRealification.conj y)

theorem normalizedWeilForm_eq (Q : LinearMap.BilinForm R V) (x y : ℂ ⊗[R] V) :
    normalizedWeilForm (H := H) (k := k) hR Q x y = coefficientWeilHermitian H Q x y :=
  complexPairing_recovery hR k Q (H.weilEquiv x) (CoefficientRealification.conj y)

theorem normalizedWeilForm_positive (P : CoefficientPolarization H k hk) :
    IsPositiveHermitian (normalizedWeilForm (H := H) (k := k) hR P.form) := by
  have he : normalizedWeilForm (H := H) (k := k) hR P.form =
      coefficientWeilHermitian H P.form := by
    funext x y
    exact normalizedWeilForm_eq hR P.form x y
  rw [he]
  exact P.positive_hermitian

theorem normalizedPairing_polarization_symmetry (P : CoefficientPolarization H k hk)
    (x y : V) : normalizedPairing hR k P.form x y =
      ((-1 : R)^k.natAbs) • normalizedPairing hR k P.form y x :=
  (normalizedPairing_symmetry_iff hR k P.form ((-1 : R)^k.natAbs)).mpr
    P.parity_symmetry x y

end CodexAIGC.MixedHodge.TateComplexLattice
