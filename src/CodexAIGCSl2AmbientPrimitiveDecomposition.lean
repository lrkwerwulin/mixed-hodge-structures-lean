import CodexAIGCSl2PositivePrimitiveBlocks
import CodexAIGCSl2PrimitiveKernelWeights

/-! The full representation as the actual iterated primitive multiplicity spaces. -/
noncomputable section
open DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

def restrictedImageEquiv {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (P : Submodule ℝ A)
    (hi : Function.Injective (f.comp P.subtype)) : P ≃ₗ[ℝ] P.map f := by
  have heq : LinearMap.range (f.comp P.subtype)=P.map f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  exact (LinearEquiv.ofInjective (f.comp P.subtype) hi).trans (LinearEquiv.ofEq _ _ heq)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def positivePrimitiveBlockIndex : ℕ := (book_positive_primitive_blocks (V := V)).choose

theorem positivePrimitiveBlockIndex_pos : 1≤positivePrimitiveBlockIndex (V := V) :=
  (book_positive_primitive_blocks (V := V)).choose_spec.1

def positivePrimitiveBlock (m : ℕ) : LieSubmodule ℝ RealSl2 V :=
  bookCasimirBlock (casimirEigenvalue m) (positivePrimitiveBlockIndex (V := V))

def positiveBlockPrimitiveEquiv (m : ℕ) :
    primitiveSpace (V := positivePrimitiveBlock (V := V) m) lambda ≃ₗ[ℝ]
      bookPrimitiveWeightSpace (V := V) m :=
  (Submodule.equivMapOfInjective (positivePrimitiveBlock (V := V) m).toSubmodule.subtype
    Subtype.val_injective (primitiveSpace (V := positivePrimitiveBlock (V := V) m) lambda)).trans
      (LinearEquiv.ofEq _ _ (book_casimirBlock_primitive_map_eq m _ positivePrimitiveBlockIndex_pos))

def positiveBlockPrimitiveLayerEquiv (m : ℕ) (j : Fin (m+1)) :
    bookPrimitiveWeightSpace (V := V) m ≃ₗ[ℝ]
      bookPrimitiveLayer (V := positivePrimitiveBlock (V := V) m) j.val := by
  let A := positivePrimitiveBlock (V := V) m
  have hp : bookPrimitiveCartan (V := A)=(m:ℝ) • 1 :=
    book_primitiveCartan_eq_smul_of_unique_primitive_weight (m:ℝ)
      (fun {_ _} P => book_casimir_block_primitive_weight m _ P)
  exact (positiveBlockPrimitiveEquiv (V := V) m).symm.trans
    (restrictedImageEquiv ((raising (V := A) ell)^j.val) (primitiveSpace lambda)
      (book_primitive_raising_injective m j.val (by omega) hp))

def bookAmbientPrimitiveDecompositionEquiv :
    (⨁ (m : ℕ),⨁ (_j : Fin (m+1)),bookPrimitiveWeightSpace (V := V) m) ≃ₗ[ℝ] V :=
  (DirectSum.congrLinearEquiv (fun m =>
    (DirectSum.congrLinearEquiv (fun j => positiveBlockPrimitiveLayerEquiv (V := V) m j)).trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
        (book_casimir_block_primitive_layers_internal m _)))).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
      (book_positive_primitive_blocks (V := V)).choose_spec.2)

end CodexAIGC.MixedHodge.Sl2Lefschetz
