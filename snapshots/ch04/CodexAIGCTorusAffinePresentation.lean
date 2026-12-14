import CodexAIGCTorusLaurentCoordinates
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
set_option autoImplicit false

open MvPolynomial
open CodexAIGC.TorusLaurentCoordinates

namespace CodexAIGC.TorusAffinePresentation

abbrev Ambient := MvPolynomial (Fin 3) ℂ
abbrev inverseRelation : Ambient := X 0 * X 1 * X 2 - 1

def relations : Ideal Ambient := Ideal.span {inverseRelation}

abbrev CoordinateRing := Ambient ⧸ relations

abbrev mk : Ambient →ₐ[ℂ] CoordinateRing := Ideal.Quotient.mkₐ ℂ relations

abbrev coordinate (j : Fin 3) : CoordinateRing := mk (X j)

theorem inverseRelation_eq_one : coordinate 0 * coordinate 1 * coordinate 2 = 1 := by
  have h : mk inverseRelation = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simp only [inverseRelation, map_sub, map_mul, map_one] at h
  exact sub_eq_zero.mp h

private theorem variable_isUnit (i : Fin 2) : IsUnit (coordinate i.castSucc) := by
  fin_cases i
  · apply IsUnit.of_mul_eq_one (coordinate 1 * coordinate 2)
    exact (mul_assoc _ _ _).symm.trans inverseRelation_eq_one
  · change IsUnit (coordinate (1 : Fin 3))
    apply IsUnit.of_mul_eq_one (coordinate 0 * coordinate 2)
    rw [← mul_assoc, mul_comm (coordinate 1) (coordinate 0), inverseRelation_eq_one]

abbrev coordinateUnit (i : Fin 2) : CoordinateRingˣ := (variable_isUnit i).unit

private def values (j : Fin 3) : LocalizedRing :=
  if h : j.val < 2 then algebraMap PolynomialRing LocalizedRing (X ⟨j.val, h⟩)
  else IsLocalization.Away.invSelf denominator

private theorem aeval_relation : aeval values inverseRelation = 0 := by
  simp only [inverseRelation, map_sub, map_mul, map_one, aeval_X]
  have h : values 0 * values 1 = algebraMap PolynomialRing LocalizedRing denominator :=
    (map_mul (algebraMap PolynomialRing LocalizedRing) _ _).symm
  rw [h]
  exact sub_eq_zero.mpr (IsLocalization.Away.mul_invSelf denominator)

private def toLocalized : CoordinateRing →ₐ[ℂ] LocalizedRing :=
  Ideal.Quotient.liftₐ relations (aeval values) (by
    intro r hr
    have h : relations ≤ RingHom.ker (aeval values).toRingHom :=
      Ideal.span_le.mpr (by
        intro s hs
        have hs' : s = inverseRelation := hs
        subst s
        exact aeval_relation)
    exact h hr)

@[simp]
theorem toLocalized_variable (i : Fin 2) :
    toLocalized (coordinate i.castSucc) = algebraMap PolynomialRing LocalizedRing (X i) := by
  change (aeval values : Ambient →ₐ[ℂ] LocalizedRing) (X i.castSucc) = _
  rw [aeval_X]
  simp only [values, show (i.castSucc).val < 2 from i.isLt, dif_pos]
  exact congrArg (fun j : Fin 2 => algebraMap PolynomialRing LocalizedRing (X j)) (Fin.ext rfl)

private theorem quotient_ext {B : Type*} [CommRing B] [Algebra ℂ B]
    {f g : CoordinateRing →ₐ[ℂ] B}
    (h : ∀ i : Fin 2, f (coordinate i.castSucc) = g (coordinate i.castSucc)) : f = g := by
  have h0 : f (coordinate 0) = g (coordinate 0) := h 0
  have h1 : f (coordinate 1) = g (coordinate 1) := h 1
  have hF : f (coordinate 0) * f (coordinate 1) * f (coordinate 2) = 1 := by
    rw [← map_mul, ← map_mul, inverseRelation_eq_one, map_one]
  have hG : g (coordinate 0) * g (coordinate 1) * g (coordinate 2) = 1 := by
    rw [← map_mul, ← map_mul, inverseRelation_eq_one, map_one]
  have h2 : f (coordinate 2) = g (coordinate 2) := by
    calc
      f (coordinate 2) = (g (coordinate 0) * g (coordinate 1) * g (coordinate 2)) * f (coordinate 2) := by
        rw [hG, one_mul]
      _ = g (coordinate 2) * (f (coordinate 0) * f (coordinate 1) * f (coordinate 2)) := by
        rw [h0, h1]
        ac_rfl
      _ = _ := by rw [hF, mul_one]
  have H : f.comp mk = g.comp mk := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  apply AlgHom.ext
  intro r
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ relations r
  exact DFunLike.congr_fun H s

/-- Polynomial presentation of the affine torus by adjoining the inverse of
the product of its two coordinates. -/
def quotientLocalizedEquiv : CoordinateRing ≃ₐ[ℂ] LocalizedRing := by
  let F := toLocalized
  let G := localizedEvaluation coordinateUnit
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · apply localized_ext
    intro i
    change F (G (algebraMap PolynomialRing LocalizedRing (X i))) = _
    rw [show G (algebraMap PolynomialRing LocalizedRing (X i)) = (coordinateUnit i : CoordinateRing) from
      localizedEvaluation_X coordinateUnit i]
    exact (congrArg F (variable_isUnit i).unit_spec).trans (toLocalized_variable i)
  · apply quotient_ext
    intro i
    change G (F (coordinate i.castSucc)) = _
    rw [show F (coordinate i.castSucc) = _ from toLocalized_variable i]
    exact (localizedEvaluation_X coordinateUnit i).trans (variable_isUnit i).unit_spec

@[simp]
theorem quotientLocalizedEquiv_variable (i : Fin 2) :
    quotientLocalizedEquiv (coordinate i.castSucc) = algebraMap PolynomialRing LocalizedRing (X i) :=
  toLocalized_variable i

#print axioms quotientLocalizedEquiv

end CodexAIGC.TorusAffinePresentation
