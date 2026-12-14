import CodexAIGCPetersSteenbrinkCh02MixedTensorStabilizer
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Eval

/-! Theorem 2.16 over an arbitrary characteristic-zero field, on a finite
matrix presentation of a linear algebraic group. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

variable (K : Type*) [Field K]

private abbrev MatSpace (n : ℕ) := Fin n → AlgebraicClosure K
private abbrev MatrixGroup (n : ℕ) := MatSpace K n ≃ₗ[AlgebraicClosure K] MatSpace K n
private abbrev CoordIndex (n : ℕ) := Bool × Fin n × Fin n

/-- Matrix entries and inverse matrix entries are affine coordinates of GL. -/
def matrixGroupCoordinates {n : ℕ} (g : MatrixGroup K n) (a : CoordIndex n) :
    AlgebraicClosure K :=
  (if a.1 then g.symm else g) (Pi.single a.2.2 1) a.2.1

/-- The subgroup is defined over K by equations on geometric points. -/
def IsAlgebraicMatrixGroup {n : ℕ} (G : Subgroup (MatrixGroup K n)) : Prop :=
  ∃ polys : Set (MvPolynomial (CoordIndex n) K), ∀ g : MatrixGroup K n,
    g ∈ G ↔ ∀ f ∈ polys,
      MvPolynomial.eval₂ (algebraMap K (AlgebraicClosure K)) (matrixGroupCoordinates K g) f = 0

private def IsGeometricallyClosed {n : ℕ} (S : Set (MatrixGroup K n)) : Prop :=
  ∃ polys : Set (MvPolynomial (CoordIndex n) (AlgebraicClosure K)), ∀ g : MatrixGroup K n,
    g ∈ S ↔ ∀ f ∈ polys, MvPolynomial.eval (matrixGroupCoordinates K g) f = 0

private def IsGeometricallyConnected {n : ℕ} (S : Set (MatrixGroup K n)) : Prop :=
  S.Nonempty ∧ ∀ A B : Set (MatrixGroup K n),
    IsGeometricallyClosed K A → IsGeometricallyClosed K B → S ⊆ A ∪ B →
      S ∩ (A ∩ B) = ∅ → S ∩ A = ∅ ∨ S ∩ B = ∅

/-- Reductivity is triviality of the geometric connected unipotent radical. -/
def MatrixGroupIsReductive {n : ℕ} (G : Subgroup (MatrixGroup K n)) : Prop :=
  ∀ U : Subgroup (MatrixGroup K n), U ≤ G →
    (∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    IsGeometricallyClosed K (U : Set (MatrixGroup K n)) →
    IsGeometricallyConnected K (U : Set (MatrixGroup K n)) →
    (∀ u ∈ U, IsNilpotent (u.toLinearMap - 1)) → U = ⊥

/-- A regular representation over K, written on its scalar-extended
carrier. The matrix entries are regular functions over K on the source. -/
structure MatrixGroupRepresentation {n : ℕ} (G : Subgroup (MatrixGroup K n)) (d : ℕ) where
  action : G →* MatrixGroup K d
  regular : ∀ i j : Fin d, ∃ f : MvPolynomial (CoordIndex n) K,
    ∀ g : G, action g (Pi.single j 1) i =
      MvPolynomial.eval₂ (algebraMap K (AlgebraicClosure K)) (matrixGroupCoordinates K g.val) f

private def extendSubmodule {d : ℕ} (U : Submodule K (Fin d → K)) :
    Submodule (AlgebraicClosure K) (MatSpace K d) :=
  Submodule.span (AlgebraicClosure K)
    (Set.range fun u : U => fun i => algebraMap K (AlgebraicClosure K) (u.val i))

def MatrixGroupRepresentation.IsInvariant {n d : ℕ} {G : Subgroup (MatrixGroup K n)}
    (ρ : MatrixGroupRepresentation K G d) (U : Submodule K (Fin d → K)) : Prop :=
  ∀ g : G, (extendSubmodule K U).map (ρ.action g).toLinearMap ≤ extendSubmodule K U

/-- Theorem 2.16. Complete reducibility says that every invariant
K-subspace admits an invariant complement over K. -/
theorem theorem_2_16 [CharZero K] (n : ℕ) (G : Subgroup (MatrixGroup K n))
    (hG : IsAlgebraicMatrixGroup K G) :
    MatrixGroupIsReductive K G ↔
      ∀ (d : ℕ) (ρ : MatrixGroupRepresentation K G d) (U : Submodule K (Fin d → K)),
        ρ.IsInvariant K U → ∃ W : Submodule K (Fin d → K), IsCompl U W ∧ ρ.IsInvariant K W := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
