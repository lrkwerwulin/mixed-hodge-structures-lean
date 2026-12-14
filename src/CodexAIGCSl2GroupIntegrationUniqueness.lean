import CodexAIGCHardLefschetzGroupUniqueness
import CodexAIGCSl2GlobalLefschetz
import CodexAIGCSl2WeightShifts
import CodexAIGCSl2PolynomialCartanDifferential

/-! The canonical polynomial group integration equals every actual group
representation with the same lower and Cartan infinitesimal operators.
Hard Lefschetz data are derived from the actual Lie module's weight spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def eigenWeightCast (B : Module.End ℝ V) {a b : ℝ} (h : a = b) :
    B.eigenspace a ≃ₗ[ℝ] B.eigenspace b := by
  subst b
  exact LinearEquiv.refl ℝ (B.eigenspace a)

omit [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V] in
@[simp] theorem eigenWeightCast_coe (B : Module.End ℝ V) {a b : ℝ}
    (h : a = b) (x : B.eigenspace a) : (eigenWeightCast B h x : V) = (x : V) := by
  cases h
  rfl

def bookIntegerLefschetzEquiv (m : ℕ) :
    bookIntegerWeightSpace (V := V) (-(m : ℤ)) ≃ₗ[ℝ]
      bookIntegerWeightSpace (V := V) (m : ℤ) :=
  (eigenWeightCast (LieModule.toEnd ℝ RealSl2 V b)
    (show ((-(m : ℤ) : ℤ) : ℝ) = -(m : ℝ) by simp)).trans
      ((bookLefschetzEquiv (V := V) m).trans
        (eigenWeightCast (LieModule.toEnd ℝ RealSl2 V b)
          (show (m : ℝ) = ((m : ℤ) : ℝ) by simp)))

theorem bookIntegerLefschetzEquiv_coe (m : ℕ)
    (x : bookIntegerWeightSpace (V := V) (-(m : ℤ))) :
    (bookIntegerLefschetzEquiv (V := V) m x : V) = ((raising ell)^m) (x : V) := by
  change (eigenWeightCast (LieModule.toEnd ℝ RealSl2 V b)
    (show (m : ℝ) = ((m : ℤ) : ℝ) by simp) (bookLefschetzEquiv (V := V) m
      (eigenWeightCast (LieModule.toEnd ℝ RealSl2 V b)
        (show ((-(m : ℤ) : ℤ) : ℝ) = -(m : ℝ) by simp) x)) : V) = _
  rw [eigenWeightCast_coe, bookLefschetzEquiv_coe, eigenWeightCast_coe]

def bookHardLefschetzOperator :
    HardLefschetzOperator (bookIntegerWeightSpace (V := V)) (raising ell) where
  internal := book_integer_weight_decomposition
  degree_two k := by
    simpa only [bookIntegerWeightSpace, raising, Int.cast_add, Int.cast_ofNat] using
      (book_raising_map_weight (V := V) (k : ℝ))
  powerEquiv := bookIntegerLefschetzEquiv
  powerEquiv_apply := bookIntegerLefschetzEquiv_coe

theorem bookHardLefschetzOperator_cartan :
    (bookHardLefschetzOperator (V := V)).cartan = LieModule.toEnd ℝ RealSl2 V b := by
  symm
  apply HardLefschetzOperator.cartan_unique
  intro k x
  exact Module.End.mem_eigenspace_iff.mp x.property

theorem bookPolynomialGroupRepresentation_unique
    (ρ : PolynomialModel.RealSl2Group →* Module.End ℝ V)
    (hL : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (PolynomialModel.lowerUnipotent t) x) ⁅ell,x⁆ 0)
    (hB : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (PolynomialModel.cartanGroupCurve t) x) ⁅b,x⁆ 0) :
    ρ = bookPolynomialGroupRepresentation (V := V) := by
  apply (bookHardLefschetzOperator (V := V)).groupRepresentation_unique
  · exact hL
  · exact bookPolynomialGroup_lower_hasDerivAt
  · intro x
    simpa only [bookHardLefschetzOperator_cartan, LieModule.toEnd_apply_apply] using hB x
  · intro x
    simpa only [bookHardLefschetzOperator_cartan, LieModule.toEnd_apply_apply] using bookPolynomialGroup_cartan_hasDerivAt x

end CodexAIGC.MixedHodge.Sl2Lefschetz
