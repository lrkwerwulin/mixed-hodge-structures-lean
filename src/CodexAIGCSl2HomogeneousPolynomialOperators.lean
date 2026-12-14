import CodexAIGCSl2HomogeneousPolynomialBasis
import CodexAIGCSl2PolynomialDerivations

/-! The book's actual polynomial derivations preserve every homogeneous
degree, so restrict to the genuine finite-dimensional polynomial space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial

theorem monomial_partial_degree (d : Fin 2 →₀ ℕ) (i j : Fin 2)
    (hi : d i≠0) :
    (Finsupp.single j 1+(d-Finsupp.single i 1)).degree=d.degree := by
  rw [degree_eq_two,degree_eq_two]
  fin_cases i <;> fin_cases j <;>
    simp [Finsupp.add_apply,Finsupp.tsub_apply] at * <;> omega

theorem monomial_mul_partial_homogeneous (m : ℕ) (d : Fin 2 →₀ ℕ)
    (r : ℝ) (hd : d.degree=m) (i j : Fin 2) :
    IsHomogeneous (X j * pderiv i (monomial d r)) m := by
  rw [pderiv_monomial]
  by_cases hi : d i=0
  · rw [hi,Nat.cast_zero,mul_zero,map_zero,mul_zero]
    exact isHomogeneous_zero (Fin 2) ℝ m
  · rw [X,monomial_mul]
    exact isHomogeneous_monomial _ ((monomial_partial_degree d i j hi).trans hd)

theorem mul_partial_homogeneous (m : ℕ) (p : Polynomial)
    (hp : IsHomogeneous p m) (i j : Fin 2) :
    IsHomogeneous (X j * pderiv i p) m := by
  change IsWeightedHomogeneous (1:Fin 2 → ℕ) p m at hp
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
      rw [map_zero,mul_zero]
      exact isHomogeneous_zero (Fin 2) ℝ m
  | add p q hp hq ihp ihq =>
      simpa only [map_add,mul_add] using ihp.add ihq
  | monomial d r hd =>
      apply monomial_mul_partial_homogeneous m d r _ i j
      rw [Finsupp.degree_eq_weight_one]
      exact hd

theorem raising_homogeneous (m : ℕ) (p : Polynomial) (hp : IsHomogeneous p m) :
    IsHomogeneous (raisingDerivation p) m := by
  change IsHomogeneous (-(X (1:Fin 2)) * pderiv (0:Fin 2) p) m
  rw [neg_mul]
  exact (mul_partial_homogeneous m p hp 0 1).neg

theorem lowering_homogeneous (m : ℕ) (p : Polynomial) (hp : IsHomogeneous p m) :
    IsHomogeneous (loweringDerivation p) m := by
  change IsHomogeneous (-(X (0:Fin 2)) * pderiv (1:Fin 2) p) m
  rw [neg_mul]
  exact (mul_partial_homogeneous m p hp 1 0).neg

theorem grading_homogeneous (m : ℕ) (p : Polynomial) (hp : IsHomogeneous p m) :
    IsHomogeneous (gradingDerivation p) m := by
  change IsHomogeneous (-(X (0:Fin 2)) * pderiv (0:Fin 2) p +
    X (1:Fin 2) * pderiv (1:Fin 2) p) m
  rw [neg_mul]
  exact ((mul_partial_homogeneous m p hp 0 0).neg).add
    (mul_partial_homogeneous m p hp 1 1)

def raisingPolynomial (m : ℕ) : Module.End ℝ (Homogeneous m) :=
  raisingDerivation.toLinearMap.restrict (fun p hp => raising_homogeneous m p hp)

def loweringPolynomial (m : ℕ) : Module.End ℝ (Homogeneous m) :=
  loweringDerivation.toLinearMap.restrict (fun p hp => lowering_homogeneous m p hp)

def gradingPolynomial (m : ℕ) : Module.End ℝ (Homogeneous m) :=
  gradingDerivation.toLinearMap.restrict (fun p hp => grading_homogeneous m p hp)

@[simp] theorem raisingPolynomial_coe (m : ℕ) (p : Homogeneous m) :
    (raisingPolynomial m p : Polynomial)=raisingDerivation (p:Polynomial) := rfl

@[simp] theorem loweringPolynomial_coe (m : ℕ) (p : Homogeneous m) :
    (loweringPolynomial m p : Polynomial)=loweringDerivation (p:Polynomial) := rfl

@[simp] theorem gradingPolynomial_coe (m : ℕ) (p : Homogeneous m) :
    (gradingPolynomial m p : Polynomial)=gradingDerivation (p:Polynomial) := rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
