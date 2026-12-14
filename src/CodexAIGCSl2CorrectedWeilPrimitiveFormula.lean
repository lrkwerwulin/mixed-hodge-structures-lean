import CodexAIGCSl2SourceWeilAction
import CodexAIGCSl2PolynomialMultiplicityGroupAction

/-! Corollary 1.26 with the coefficient dictated by the actual matrix
w = [[0,1],[-1,0]] and the book's actual raising operator. For that matrix
the sign is (-1)^(r-j); the opposite matrix has the printed (-1)^j sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

theorem correctedWeil_factorial_scalar (m j : ℕ) :
    (((-1 : ℝ)^j * ((m.factorial : ℝ) / ((m-j).factorial : ℝ))) * (-1 : ℝ)^j) =
      (((-1 : ℝ)^(m-j) * ((j.factorial : ℝ) / ((m-j).factorial : ℝ))) *
        ((-1 : ℝ)^(m-j) * ((m.factorial : ℝ) / (j.factorial : ℝ)))) := by
  have hs (a : ℕ) : (-1 : ℝ)^a * (-1 : ℝ)^a = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (m.factorial : ℝ) / ((m-j).factorial : ℝ) := by
      calc
        _ = ((-1 : ℝ)^j * (-1 : ℝ)^j) *
            ((m.factorial : ℝ) / ((m-j).factorial : ℝ)) := by ring
        _ = _ := by rw [hs]; simp
    _ = _ := by
      have hfj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      have hfr : ((m-j).factorial : ℝ) ≠ 0 := by exact_mod_cast (m-j).factorial_ne_zero
      symm
      calc
        _ = ((-1 : ℝ)^(m-j) * (-1 : ℝ)^(m-j)) *
            (((j.factorial : ℝ) / ((m-j).factorial : ℝ)) *
              ((m.factorial : ℝ) / (j.factorial : ℝ))) := by ring
        _ = _ := by rw [hs]; field_simp [hfj, hfr]

theorem homogeneousGroup_sourceWeil_monomial (m : ℕ) (j : Fin (m+1)) :
    homogeneousGroupRepresentation m sourceWeilGroupElement (monomialBasis m j) =
      ((-1 : ℝ)^j.val) • monomialBasis m ⟨m-j.val, by omega⟩ := by
  apply Subtype.ext
  change polynomialGroupRepresentation sourceWeilGroupElement
      (monomialBasis m j : Polynomial) = _
  rw [polynomialGroup_sourceWeil_monomial]
  simp only [Submodule.coe_smul, monomialBasis_coe_X_powers,
    Nat.sub_sub_self (by omega : j.val ≤ m)]

theorem primitiveBasis_sourceWeil (m : ℕ) (j : Fin (m+1)) :
    homogeneousGroupRepresentation m sourceWeilGroupElement (primitiveBasis m j) =
      ((-1 : ℝ)^(m-j.val) * ((j.val.factorial : ℝ) / ((m-j.val).factorial : ℝ))) •
        primitiveBasis m ⟨m-j.val, by omega⟩ := by
  rw [primitiveBasis_apply, primitiveBasis_apply,
    raising_generator_factorial m j.val (by omega), map_smul,
    homogeneousGroup_sourceWeil_monomial,
    raising_generator_factorial m (m-j.val) (by omega), smul_smul, smul_smul]
  congr 1
  simpa only [Nat.sub_sub_self (by omega : j.val ≤ m)] using
    correctedWeil_factorial_scalar m j.val

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open scoped TensorProduct
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem bookPolynomialGroup_sourceWeil_primitive (m : ℕ)
    (v : bookPrimitiveWeightSpace (V := V) m) (j : Fin (m+1)) :
    bookPolynomialGroupRepresentation (V := V) PolynomialModel.sourceWeilGroupElement
      (((raising (V := V) ell)^j.val) (v : V)) =
      ((-1 : ℝ)^(m-j.val) * ((j.val.factorial : ℝ) / ((m-j.val).factorial : ℝ))) •
        (((raising (V := V) ell)^(m-j.val)) (v : V)) := by
  let tv := (TrivialMultiplicity.linearEquiv (bookPrimitiveWeightSpace (V := V) m)).symm v
  have hb (i : Fin (m+1)) :
      polynomialMultiplicityMap (V := V) m (PolynomialModel.primitiveBasis m i ⊗ₜ[ℝ] tv) =
        ((raising (V := V) ell)^i.val) (v : V) := by
    exact (bookPolynomialMultiplicityDecompositionEquiv_basis_tmul m i tv).trans
      (by rw [LinearEquiv.apply_symm_apply])
  rw [← hb j, bookPolynomialGroupRepresentation_multiplicity,
    PolynomialModel.primitiveBasis_sourceWeil, ← TensorProduct.smul_tmul', map_smul,
    hb ⟨m-j.val, by omega⟩]

end CodexAIGC.MixedHodge.Sl2Lefschetz
