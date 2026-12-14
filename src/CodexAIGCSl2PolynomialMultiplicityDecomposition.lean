import CodexAIGCSl2PolynomialTensorCoordinates
import CodexAIGCSl2TrivialMultiplicity
import CodexAIGCSl2AmbientPrimitiveCoefficients

/-! The whole representation has actual homogeneous-polynomial tensor
multiplicity coordinates. The map sends L^j(x^m) tensor v to actual L^j(v).
Lie compatibility is a separate theorem, not an input to this linear construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open scoped TensorProduct DirectSum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

abbrev polynomialMultiplicity (m : ℕ) :=
  PolynomialModel.Homogeneous m ⊗[ℝ] TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)

def polynomialMultiplicityCoordinates (m : ℕ) :
    polynomialMultiplicity (V := V) m ≃ₗ[ℝ]
      ⨁ (_j : Fin (m+1)), bookPrimitiveWeightSpace (V := V) m :=
  (PolynomialModel.tensorCoordinates (TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) m).trans
    (DirectSum.congrLinearEquiv (fun _j : Fin (m+1) =>
      TrivialMultiplicity.linearEquiv (bookPrimitiveWeightSpace (V := V) m)))

def bookPolynomialMultiplicityDecompositionEquiv :
    (⨁ (m : ℕ), polynomialMultiplicity (V := V) m) ≃ₗ[ℝ] V :=
  (DirectSum.congrLinearEquiv (fun m => polynomialMultiplicityCoordinates (V := V) m)).trans
    (bookAmbientPrimitiveDecompositionEquiv (V := V))

omit [FiniteDimensional ℝ V] in
theorem polynomialMultiplicityCoordinates_basis_tmul (m : ℕ) (j : Fin (m+1))
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    polynomialMultiplicityCoordinates (V := V) m
      (PolynomialModel.primitiveBasis m j ⊗ₜ[ℝ] v) =
        DirectSum.lof ℝ (Fin (m+1)) (fun _ => bookPrimitiveWeightSpace (V := V) m) j
          (TrivialMultiplicity.linearEquiv _ v) := by
  rw [polynomialMultiplicityCoordinates, LinearEquiv.trans_apply,
    PolynomialModel.tensorCoordinates_basis_tmul, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof]
  rfl

theorem bookAmbientPrimitiveDecompositionEquiv_lof (m : ℕ) (j : Fin (m+1))
    (v : bookPrimitiveWeightSpace (V := V) m) :
    bookAmbientPrimitiveDecompositionEquiv (V := V)
      (DirectSum.lof ℝ ℕ
        (fun r => ⨁ (_j : Fin (r+1)),bookPrimitiveWeightSpace (V := V) r) m
        (DirectSum.lof ℝ (Fin (m+1)) (fun _ => bookPrimitiveWeightSpace (V := V) m) j v)) =
      ((raising (V := V) ell)^j.val) v.val := by
  simp only [bookAmbientPrimitiveDecompositionEquiv, LinearEquiv.trans_apply,
    DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, LinearEquiv.ofBijective_apply]
  change DirectSum.coeLinearMap (fun r => (positivePrimitiveBlock (V := V) r).toSubmodule)
    (DirectSum.lof ℝ ℕ (fun r => (positivePrimitiveBlock (V := V) r).toSubmodule) m
      (((DirectSum.congrLinearEquiv (fun j => positiveBlockPrimitiveLayerEquiv (V := V) m j)).trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
          (book_casimir_block_primitive_layers_internal m _)))
        (DirectSum.lof ℝ (Fin (m+1)) (fun _ => bookPrimitiveWeightSpace (V := V) m) j v))) = _
  rw [DirectSum.coeLinearMap_lof]
  simp only [LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.ofBijective_apply]
  change ((DirectSum.coeLinearMap (fun k : Fin (m+1) =>
    bookPrimitiveLayer (V := positivePrimitiveBlock (V := V) m) k.val)
      (DirectSum.lof ℝ (Fin (m+1))
        (fun k => bookPrimitiveLayer (V := positivePrimitiveBlock (V := V) m) k.val)
          j (positiveBlockPrimitiveLayerEquiv m j v)) : positivePrimitiveBlock (V := V) m) : V) = _
  rw [DirectSum.coeLinearMap_lof]
  exact positiveBlockPrimitiveLayerEquiv_coe (V := V) m j v

theorem bookPolynomialMultiplicityDecompositionEquiv_basis_tmul (m : ℕ) (j : Fin (m+1))
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    bookPolynomialMultiplicityDecompositionEquiv (V := V)
      (DirectSum.lof ℝ ℕ (polynomialMultiplicity (V := V)) m
        (PolynomialModel.primitiveBasis m j ⊗ₜ[ℝ] v)) =
      ((raising (V := V) ell)^j.val) (TrivialMultiplicity.linearEquiv _ v).val := by
  change bookAmbientPrimitiveDecompositionEquiv (V := V)
    ((DirectSum.congrLinearEquiv (fun r => polynomialMultiplicityCoordinates (V := V) r))
      (DirectSum.lof ℝ ℕ (polynomialMultiplicity (V := V)) m
        (PolynomialModel.primitiveBasis m j ⊗ₜ[ℝ] v))) = _
  rw [DirectSum.coe_congrLinearEquiv,DirectSum.lmap_lof]
  change bookAmbientPrimitiveDecompositionEquiv (V := V)
    (DirectSum.lof ℝ ℕ
      (fun r => ⨁ (_j : Fin (r+1)),bookPrimitiveWeightSpace (V := V) r) m
      (polynomialMultiplicityCoordinates (V := V) m
        (PolynomialModel.primitiveBasis m j ⊗ₜ[ℝ] v))) = _
  rw [polynomialMultiplicityCoordinates_basis_tmul]
  exact bookAmbientPrimitiveDecompositionEquiv_lof m j _

end CodexAIGC.MixedHodge.Sl2Lefschetz
