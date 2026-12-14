import CodexAIGCSl2PolynomialStringBasis

/-! The genuine polynomial representation maps to any actual primitive string. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]
namespace PrimitiveWeightVector
variable {w : V} {μ : ℝ} (P : PrimitiveWeightVector (-b) lambda w μ)
  (m : ℕ) (hm : μ=-(m:ℝ))

theorem bookStringPolynomialEquiv_basis (j : Fin (m+1)) :
    P.bookStringPolynomialEquiv m hm (P.bookStringBasis m hm j) =
      PolynomialModel.primitiveBasis m j := by
  change bookPolynomialStringEquiv m
    (P.bookStringLinearEquiv (PolynomialModel.generatorPrimitive m) m hm rfl
      (P.bookStringBasis m hm j)) = _
  rw [P.bookStringLinearEquiv_basis]
  rfl

def polynomialPrimitiveIntertwiner : PolynomialModel.Homogeneous m →ₗ⁅ℝ,RealSl2⁆ V :=
  (P.bookStringSubmodule m hm).incl.comp (P.bookStringPolynomialEquiv m hm).symm.toLieModuleHom

theorem polynomialPrimitiveIntertwiner_basis (j : Fin (m+1)) :
    P.polynomialPrimitiveIntertwiner m hm (PolynomialModel.primitiveBasis m j) =
      ((raising (V := V) ell)^j.val) w := by
  rw [← P.bookStringPolynomialEquiv_basis m hm j]
  change (((P.bookStringPolynomialEquiv m hm).symm
    ((P.bookStringPolynomialEquiv m hm) (P.bookStringBasis m hm j))).val : V) = _
  rw [LieModuleEquiv.symm_apply_apply]
  exact P.bookStringBasis_coe m hm j

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz
