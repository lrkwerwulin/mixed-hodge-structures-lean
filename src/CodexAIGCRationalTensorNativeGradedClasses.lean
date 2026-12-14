import CodexAIGCRationalTensorNativeGraded
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance nativeClassesC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance nativeClassesD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M

theorem tensorRationalNativeWeightGradedIso_class (m n : ℤ) (z : ℂ)
    (x : ((C.tensor D N M).weight n).step m) :
    let P := ((C.tensor D N M).weight n).step m
    let Q := ((C.tensor D N M).weight n).step (m-1)
    let T := ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weight n).step m
    let S := ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weight n).step (m-1)
    let q := Submodule.toBaseChange.toLinearEquiv ℂ P (z ⊗ₜ[ℚ] x)
    let y : T := ⟨C.tensorScalarCoordinates D n q.val,
      GradedSubspaceEquivalence.preserves (C.tensorScalarCoordinates D n)
        (P.baseChange ℂ) T (C.tensorScalarCoordinates_weight D N M n m) q.val q.property⟩
    ((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom
      (z ⊗ₜ[ℚ] gradedClass P Q x) = gradedClass T S y := by
  dsimp only
  let P := ((C.tensor D N M).weight n).step m
  let Q := ((C.tensor D N M).weight n).step (m-1)
  let e := ambientGradedComparison P Q (((C.tensor D N M).weight n).predecessor_le m)
  have h := ambientGradedComparison_tmul_class P Q
    (((C.tensor D N M).weight n).predecessor_le m) z x
  have hi : e.symm (z ⊗ₜ[ℚ] gradedClass P Q x) =
      gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
        (Submodule.toBaseChange.toLinearEquiv ℂ P (z ⊗ₜ[ℚ] x)) := by
    rw [←h, LinearEquiv.symm_apply_apply]
  change GradedSubspaceEquivalence.equiv (C.tensorScalarCoordinates D n)
    (P.baseChange ℂ) (Q.baseChange ℂ)
    (((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weight n).step m)
    (((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weight n).step (m-1))
    (C.tensorScalarCoordinates_weight D N M n m)
    (C.tensorScalarCoordinates_weight D N M n (m-1))
    (e.symm (z ⊗ₜ[ℚ] gradedClass P Q x)) = _
  rw [hi]
  rfl
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex