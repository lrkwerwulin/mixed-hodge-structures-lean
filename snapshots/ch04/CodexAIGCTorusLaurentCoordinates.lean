import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section
set_option autoImplicit false

open MvPolynomial

namespace CodexAIGC.TorusLaurentCoordinates

abbrev PolynomialRing := MvPolynomial (Fin 2) ℂ
abbrev denominator : PolynomialRing := X 0 * X 1

/-- The affine torus ring used in the Stacks formalization of Tag 0D5E. -/
abbrev LocalizedRing := Localization.Away denominator

/-- The group algebra in the chapter's original torus scheme. -/
abbrev LaurentRing := AddMonoidAlgebra ℂ (Fin 2 → ℤ)

abbrev latticeGenerator (i : Fin 2) : Multiplicative (Fin 2 → ℤ) :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem lattice_decomposition (v : Multiplicative (Fin 2 → ℤ)) :
    v = latticeGenerator 0 ^ v.toAdd 0 * latticeGenerator 1 ^ v.toAdd 1 := by
  change v.toAdd = v.toAdd 0 • Pi.single (0 : Fin 2) (1 : ℤ) +
    v.toAdd 1 • Pi.single (1 : Fin 2) (1 : ℤ)
  funext i
  fin_cases i <;> simp

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- Evaluation of a Laurent monomial at two units. -/
def latticeEvaluation (z : Fin 2 → Bˣ) : Multiplicative (Fin 2 → ℤ) →* Bˣ where
  toFun v := z 0 ^ v.toAdd 0 * z 1 ^ v.toAdd 1
  map_one' := by simp
  map_mul' v w := by
    change z 0 ^ (v.toAdd 0 + w.toAdd 0) * z 1 ^ (v.toAdd 1 + w.toAdd 1) = _
    rw [zpow_add, zpow_add]
    ac_rfl

def laurentEvaluation (z : Fin 2 → Bˣ) : LaurentRing →ₐ[ℂ] B :=
  AddMonoidAlgebra.lift ℂ B (Fin 2 → ℤ) ((Units.coeHom B).comp (latticeEvaluation z))

abbrev laurentUnit (i : Fin 2) : LaurentRingˣ :=
  (AddMonoidAlgebra.of ℂ (Fin 2 → ℤ)).toHomUnits (latticeGenerator i)

@[simp]
theorem laurentEvaluation_unit (z : Fin 2 → Bˣ) (i : Fin 2) :
    laurentEvaluation z (laurentUnit i : LaurentRing) = (z i : B) := by
  fin_cases i <;>
    simp [laurentEvaluation, latticeEvaluation, latticeGenerator, AddMonoidAlgebra.of,
      AddMonoidAlgebra.lift_single]

/-- Two algebra morphisms out of the Laurent ring agree when they agree on
the two coordinate monomials. -/
theorem laurent_ext {f g : LaurentRing →ₐ[ℂ] B}
    (h : ∀ i, f (laurentUnit i : LaurentRing) = g (laurentUnit i : LaurentRing)) : f = g := by
  let F := (f.toRingHom.toMonoidHom.comp (AddMonoidAlgebra.of ℂ (Fin 2 → ℤ))).toHomUnits
  let G := (g.toRingHom.toMonoidHom.comp (AddMonoidAlgebra.of ℂ (Fin 2 → ℤ))).toHomUnits
  have hUnits (i : Fin 2) : F (latticeGenerator i) = G (latticeGenerator i) :=
    Units.ext (h i)
  apply AddMonoidAlgebra.algHom_ext
  intro v
  change ↑(F (Multiplicative.ofAdd v)) = (↑(G (Multiplicative.ofAdd v)) : B)
  apply congrArg (fun z : Bˣ => (z : B))
  rw [lattice_decomposition (Multiplicative.ofAdd v), map_mul, map_mul,
    map_zpow, map_zpow, map_zpow, map_zpow, hUnits, hUnits]

private theorem localized_generator_isUnit (i : Fin 2) :
    IsUnit (algebraMap PolynomialRing LocalizedRing (X i)) := by
  apply IsLocalization.Away.isUnit_of_dvd denominator
  fin_cases i
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

abbrev localizedUnit (i : Fin 2) : LocalizedRingˣ := (localized_generator_isUnit i).unit

private theorem eval_denominator_isUnit (z : Fin 2 → Bˣ) :
    IsUnit (aeval (fun i => (z i : B)) denominator) := by
  simpa only [denominator, map_mul, aeval_X] using (z 0).isUnit.mul (z 1).isUnit

/-- Evaluation of the localized polynomial coordinates at two units. -/
def localizedEvaluation (z : Fin 2 → Bˣ) : LocalizedRing →ₐ[ℂ] B :=
  IsLocalization.liftAlgHom (f := aeval (fun i => (z i : B))) (M := Submonoid.powers denominator)
    (fun r => by
      obtain ⟨n, hn⟩ := r.property
      have hr : (r : PolynomialRing) = denominator ^ n := hn.symm
      rw [hr, map_pow]
      exact (eval_denominator_isUnit z).pow n)

@[simp]
theorem localizedEvaluation_X (z : Fin 2 → Bˣ) (i : Fin 2) :
    localizedEvaluation z (algebraMap PolynomialRing LocalizedRing (X i)) = (z i : B) := by
  rw [localizedEvaluation, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact aeval_X _ _

theorem localized_ext {f g : LocalizedRing →ₐ[ℂ] B}
    (h : ∀ i, f (algebraMap PolynomialRing LocalizedRing (X i)) =
      g (algebraMap PolynomialRing LocalizedRing (X i))) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers denominator)
  apply MvPolynomial.ringHom_ext
  · intro r
    change f (algebraMap PolynomialRing LocalizedRing (algebraMap ℂ PolynomialRing r)) =
      g (algebraMap PolynomialRing LocalizedRing (algebraMap ℂ PolynomialRing r))
    rw [← IsScalarTower.algebraMap_apply, f.commutes, g.commutes]
  · exact h

/-- The polynomial localization is the same complex algebra as the actual
group-algebra coordinate ring in the original torus declaration. -/
def localizedLaurentEquiv : LocalizedRing ≃ₐ[ℂ] LaurentRing := by
  let F := localizedEvaluation laurentUnit
  let G := laurentEvaluation localizedUnit
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · apply laurent_ext
    intro i
    change F (G (laurentUnit i : LaurentRing)) = (laurentUnit i : LaurentRing)
    change localizedEvaluation laurentUnit (laurentEvaluation localizedUnit (laurentUnit i)) = _
    rw [laurentEvaluation_unit]
    exact localizedEvaluation_X laurentUnit i
  · apply localized_ext
    intro i
    change laurentEvaluation localizedUnit
      (localizedEvaluation laurentUnit (algebraMap PolynomialRing LocalizedRing (X i))) = _
    rw [localizedEvaluation_X, laurentEvaluation_unit]
    exact (localized_generator_isUnit i).unit_spec

#print axioms laurent_ext
#print axioms localizedLaurentEquiv

end CodexAIGC.TorusLaurentCoordinates
