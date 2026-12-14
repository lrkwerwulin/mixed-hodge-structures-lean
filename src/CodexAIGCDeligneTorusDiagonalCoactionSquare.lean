import CodexAIGCCoefficientWeightCoactionScalarSquare

/-! Restriction of the actual complexified S coaction along the diagonal
Gm morphism, and its comparison with the original coefficient weight
coaction. No original-coefficient S representation is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

def sumCharacterIndices : (ℤ × ℤ) →+ ℤ where
  toFun i := i.1+i.2
  map_zero' := by simp
  map_add' i j := by dsimp; abel

def diagonalCoordinateMap : CoordinateAlgebra →ₐ[ℂ] AddMonoidAlgebra ℂ ℤ :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ sumCharacterIndices

theorem diagonalCoordinateMap_character (i : ℤ × ℤ) :
    diagonalCoordinateMap (SplitTorus.character ℂ (ℤ × ℤ) i) =
      SplitTorus.character ℂ ℤ (i.1+i.2) := by
  simp [diagonalCoordinateMap,SplitTorus.character,sumCharacterIndices]

namespace RealComodule
variable {W : Type u} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  (C : RealComodule W)

def nativeDiagonalCoaction : RealComplexification.Carrier W →ₗ[ℂ]
    AddMonoidAlgebra ℂ ℤ ⊗[ℂ] RealComplexification.Carrier W :=
  (diagonalCoordinateMap.toLinearMap.rTensor _).comp C.nativeCoaction

def realDiagonalCoactionInNativeCoordinates : W →ₗ[ℝ]
    AddMonoidAlgebra ℂ ℤ ⊗[ℂ] RealComplexification.Carrier W :=
  ((diagonalCoordinateMap.toLinearMap.rTensor _).restrictScalars ℝ).comp
    (realRepresentationTensorEmbedding.comp C.coaction)

omit [FiniteDimensional ℝ W] in
theorem realDiagonalCoactionInNativeCoordinates_eq (x : W) :
    C.realDiagonalCoactionInNativeCoordinates x =
      C.nativeDiagonalCoaction (RealComplexification.realEmbedding W x) := by
  change diagonalCoordinateMap.toLinearMap.rTensor _
    (realRepresentationTensorEmbedding (C.coaction x)) = _
  rw [←C.nativeCoaction_realEmbedding]
  rfl

theorem nativeDiagonalCoaction_weight (k : ℤ) (x : RealComplexification.Carrier W)
    (hx : x ∈ C.toRealHodgeStructure.complexWeight k) :
    C.nativeDiagonalCoaction x = coefficientWeightCharacter ℂ k ⊗ₜ[ℂ] x := by
  let f := C.nativeDiagonalCoaction
  let g := TensorProduct.mk ℂ (AddMonoidAlgebra ℂ ℤ)
    (RealComplexification.Carrier W) (coefficientWeightCharacter ℂ k)
  have hker : C.toRealHodgeStructure.complexWeight k ≤ LinearMap.ker (f-g) := by
    unfold RealHodgeStructure.complexWeight
    apply iSup_le
    intro i
    apply iSup_le
    intro hi y hy
    change f y - g y = 0
    apply sub_eq_zero.mpr
    change diagonalCoordinateMap.toLinearMap.rTensor _ (C.toRepresentation.coaction y) = _
    have hweight : y ∈ C.toRepresentation.weightSpace (-i.1,-i.2) := hy
    rw [(C.toRepresentation.mem_weightSpace (-i.1,-i.2) y).mp hweight,
      LinearMap.rTensor_tmul]
    change diagonalCoordinateMap (SplitTorus.character ℂ (ℤ × ℤ) (-i.1,-i.2)) ⊗ₜ[ℂ] y = g y
    rw [diagonalCoordinateMap_character]
    have he : -i.1 + -i.2 = -k := by omega
    rw [he]
    rfl
  exact sub_eq_zero.mp (hker hx)

end RealComodule

variable {R : Type u} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Finite R V]

theorem originalWeightCoaction_realDiagonal_square (H : CoefficientHodgeStructure R V)
    (k : ℤ) (hk : H.IsWeight k) (x : CoefficientRealification.Carrier R V) :
    CoefficientWeightScalarSquare.scalarTensorComparison R V
      (((coefficientWeightCharacterComodule R V k).coaction.baseChange ℝ) x) =
    H.realificationComodule.nativeDiagonalCoaction
      (RealComplexification.realEmbedding (CoefficientRealification.Carrier R V) x) := by
  rw [CoefficientWeightScalarSquare.original_coaction_scalar_square]
  apply Eq.symm
  apply RealComodule.nativeDiagonalCoaction_weight
  rw [H.realificationComodule_realHodge,
    H.realHodge.complexWeight_eq_top_of_isWeight k hk]
  trivial

theorem originalWeightCoaction_actualRealDiagonal_square (H : CoefficientHodgeStructure R V)
    (k : ℤ) (hk : H.IsWeight k) (x : CoefficientRealification.Carrier R V) :
    CoefficientWeightScalarSquare.scalarTensorComparison R V
      (((coefficientWeightCharacterComodule R V k).coaction.baseChange ℝ) x) =
    H.realificationComodule.realDiagonalCoactionInNativeCoordinates x := by
  rw [RealComodule.realDiagonalCoactionInNativeCoordinates_eq]
  exact originalWeightCoaction_realDiagonal_square H k hk x

end CodexAIGC.MixedHodge.ComplexDeligneTorus
