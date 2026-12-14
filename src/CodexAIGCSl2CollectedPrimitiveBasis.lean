import CodexAIGCSl2AmbientPrimitiveCoefficients
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! A genuine basis of the whole representation obtained from bases of the
ambient primitive multiplicity spaces and actual powers of L. -/
noncomputable section
open DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def primitiveMultiplicityDimension (m : ℕ) : ℕ := Module.finrank ℝ (bookPrimitiveWeightSpace (V := V) m)
def primitiveMultiplicityBasis (m : ℕ) : Module.Basis
    (Fin (primitiveMultiplicityDimension (V := V) m)) ℝ (bookPrimitiveWeightSpace (V := V) m) :=
  Module.finBasis ℝ _

def primitiveBlockCollectedBasis (m : ℕ) : Module.Basis
    (Σ _j : Fin (m+1),Fin (primitiveMultiplicityDimension (V := V) m)) ℝ
      (positivePrimitiveBlock (V := V) m) :=
  (book_casimir_block_primitive_layers_internal (V := V) m
    (positivePrimitiveBlockIndex (V := V))).collectedBasis
      (fun j => (primitiveMultiplicityBasis (V := V) m).map
        (positiveBlockPrimitiveLayerEquiv (V := V) m j))

def collectedPrimitiveBasis : Module.Basis
    (Σ m : ℕ,Σ _j : Fin (m+1),Fin (primitiveMultiplicityDimension (V := V) m)) ℝ V :=
  (book_positive_primitive_blocks (V := V)).choose_spec.2.collectedBasis
    (fun m => primitiveBlockCollectedBasis (V := V) m)

theorem collectedPrimitiveBasis_apply (m : ℕ) (j : Fin (m+1))
    (k : Fin (primitiveMultiplicityDimension (V := V) m)) :
    collectedPrimitiveBasis (V := V) ⟨m,⟨j,k⟩⟩=
      ((raising ell)^j.val) (primitiveMultiplicityBasis (V := V) m k : V) := by
  have houter : collectedPrimitiveBasis (V := V) ⟨m,⟨j,k⟩⟩=
      (primitiveBlockCollectedBasis (V := V) m ⟨j,k⟩ : V) :=
    congrFun ((book_positive_primitive_blocks (V := V)).choose_spec.2.collectedBasis_coe
      (fun r => primitiveBlockCollectedBasis (V := V) r)) ⟨m,⟨j,k⟩⟩
  have hinner : primitiveBlockCollectedBasis (V := V) m ⟨j,k⟩=
      (positiveBlockPrimitiveLayerEquiv (V := V) m j
        (primitiveMultiplicityBasis (V := V) m k) : positivePrimitiveBlock (V := V) m) :=
    congrFun ((book_casimir_block_primitive_layers_internal (V := V) m
      (positivePrimitiveBlockIndex (V := V))).collectedBasis_coe
        (fun i => (primitiveMultiplicityBasis (V := V) m).map
          (positiveBlockPrimitiveLayerEquiv (V := V) m i))) ⟨j,k⟩
  rw [houter,hinner]
  exact positiveBlockPrimitiveLayerEquiv_coe (V := V) m j _

end CodexAIGC.MixedHodge.Sl2Lefschetz
