import CodexAIGCSl2GlobalWeightDecomposition
import CodexAIGCSl2BlockLefschetz
import CodexAIGCSl2LiePowerNaturality

/-! The full finite-dimensional representation has the book's actual
power-induced isomorphism L^m : V^{-m} ≃ V^m. -/
noncomputable section
open DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def bookCasimirBlockLefschetzEquiv (r m : ℕ) (n : ℕ∞) :
    (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).eigenspace
      (-(m:ℝ)) ≃ₗ[ℝ]
    (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).eigenspace
      (m:ℝ) := (book_block_lefschetz_exists (V := V) r m n).choose

theorem bookCasimirBlockLefschetzEquiv_coe (r m : ℕ) (n : ℕ∞)
    (v : (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).eigenspace
      (-(m:ℝ))) :
    (bookCasimirBlockLefschetzEquiv (V := V) r m n v : bookCasimirBlock (V := V) (casimirEigenvalue r) n)=
      ((raising (V := bookCasimirBlock (V := V) (casimirEigenvalue r) n) ell)^m) v :=
  (book_block_lefschetz_exists (V := V) r m n).choose_spec v

def bookLefschetzEquiv (m : ℕ) :
    (LieModule.toEnd ℝ RealSl2 V b).eigenspace (-(m:ℝ)) ≃ₗ[ℝ]
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace (m:ℝ) :=
  (blockWeightDecompositionEquiv (V := V) (-(m:ℝ))).symm.trans
    ((DirectSum.congrLinearEquiv (fun r => bookCasimirBlockLefschetzEquiv (V := V) r m
      (positivePrimitiveBlockIndex (V := V)))).trans
        (blockWeightDecompositionEquiv (V := V) (m:ℝ)))

theorem bookLefschetzEquiv_coe (m : ℕ)
    (v : (LieModule.toEnd ℝ RealSl2 V b).eigenspace (-(m:ℝ))) :
    (bookLefschetzEquiv (V := V) m v : V)=((raising ell)^m) (v:V) := by
  apply positivePrimitiveBlockProjection_ext
  intro r
  let x := (blockWeightDecompositionEquiv (V := V) (-(m:ℝ))).symm v
  change positivePrimitiveBlockProjection (V := V) r
    (blockWeightDecompositionEquiv (m:ℝ)
      ((DirectSum.congrLinearEquiv (fun r => bookCasimirBlockLefschetzEquiv (V := V) r m
        (positivePrimitiveBlockIndex (V := V)))) x) : V)=_
  rw [blockWeightDecompositionEquiv_component]
  change (bookCasimirBlockLefschetzEquiv (V := V) r m
    (positivePrimitiveBlockIndex (V := V)) (x r)).val=_
  rw [bookCasimirBlockLefschetzEquiv_coe]
  have hx := blockWeightDecompositionEquiv_symm_component (V := V) (-(m:ℝ)) v r
  change (x r : positivePrimitiveBlock (V := V) r)=
    positivePrimitiveBlockProjection (V := V) r (v:V) at hx
  rw [hx]
  exact (lieMap_raising_pow (positivePrimitiveBlockProjection (V := V) r) m (v:V)).symm

end CodexAIGC.MixedHodge.Sl2Lefschetz

