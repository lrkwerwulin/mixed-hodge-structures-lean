import CodexAIGCGradedTensorInclusions
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

theorem gradedTensorInclusion_d_class (n i j a b m : ℤ) (hij : i+j=n) (hab : a+b=m)
    (x : (C.weight i).step a) (y : (D.weight j).step b) :
    (C.tensor D N M).gradedDifferential m n (n+1)
      (C.gradedTensorInclusion D N M n i j a b m hij hab
        (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[K]
          ((D.weight j).gradedDenominator b).mkQ y)) =
    C.gradedTensorInclusion D N M (n+1) (i+1) j a b m (by omega) hab
      (C.gradedDifferential a i (i+1) (((C.weight i).gradedDenominator a).mkQ x) ⊗ₜ[K]
        ((D.weight j).gradedDenominator b).mkQ y) +
    i.negOnePow • C.gradedTensorInclusion D N M (n+1) i (j+1) a b m (by omega) hab
      (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[K]
        D.gradedDifferential b j (j+1) (((D.weight j).gradedDenominator b).mkQ y)) := by
  rw [gradedTensorInclusion_class]
  change gradedClass _ _ ⟨_,_⟩ = _
  change _ = C.gradedTensorInclusion D N M (n+1) (i+1) j a b m _ hab
    (((C.weight (i+1)).gradedDenominator a).mkQ
      ⟨(C.complex.d i (i+1)).hom x,C.weight_preserves i (i+1) a ⟨x,x.property,rfl⟩⟩ ⊗ₜ[K]
      ((D.weight j).gradedDenominator b).mkQ y) +
    i.negOnePow • C.gradedTensorInclusion D N M (n+1) i (j+1) a b m _ hab
      (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[K]
        ((D.weight (j+1)).gradedDenominator b).mkQ
          ⟨(D.complex.d j (j+1)).hom y,D.weight_preserves j (j+1) b ⟨y,y.property,rfl⟩⟩)
  rw [gradedTensorInclusion_class, gradedTensorInclusion_class]
  simp only [Units.smul_def]
  change (((C.tensor D N M).weight (n+1)).gradedDenominator m).mkQ _ =
    (((C.tensor D N M).weight (n+1)).gradedDenominator m).mkQ _ +
    (i.negOnePow : ℤ) • (((C.tensor D N M).weight (n+1)).gradedDenominator m).mkQ _
  rw [← map_zsmul, ← map_add]
  congr 1
  apply Subtype.ext
  exact CochainTensor.inclusion_d_tmul C.complex D.complex i j n hij x.val y.val
theorem gradedTensorInclusion_d (n i j a b m : ℤ) (hij : i+j=n) (hab : a+b=m)
    (t : (C.weight i).Graded a ⊗[K] (D.weight j).Graded b) :
    (C.tensor D N M).gradedDifferential m n (n+1)
      (C.gradedTensorInclusion D N M n i j a b m hij hab t) =
    C.gradedTensorInclusion D N M (n+1) (i+1) j a b m (by omega) hab
      (TensorProduct.map (C.gradedDifferential a i (i+1)) LinearMap.id t) +
    i.negOnePow • C.gradedTensorInclusion D N M (n+1) i (j+1) a b m (by omega) hab
      (TensorProduct.map LinearMap.id (D.gradedDifferential b j (j+1)) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    obtain ⟨x,rfl⟩ := ((C.weight i).gradedDenominator a).mkQ_surjective x
    obtain ⟨y,rfl⟩ := ((D.weight j).gradedDenominator b).mkQ_surjective y
    simpa only [TensorProduct.map_tmul,LinearMap.id_apply] using
      C.gradedTensorInclusion_d_class D N M n i j a b m hij hab x y
  | add x y hx hy =>
    simpa only [map_add,smul_add,hx,hy] using
      (add_add_add_comm
        (C.gradedTensorInclusion D N M (n+1) (i+1) j a b m (by omega) hab
          (TensorProduct.map (C.gradedDifferential a i (i+1)) LinearMap.id x))
        (i.negOnePow • C.gradedTensorInclusion D N M (n+1) i (j+1) a b m (by omega) hab
          (TensorProduct.map LinearMap.id (D.gradedDifferential b j (j+1)) x))
        (C.gradedTensorInclusion D N M (n+1) (i+1) j a b m (by omega) hab
          (TensorProduct.map (C.gradedDifferential a i (i+1)) LinearMap.id y))
        (i.negOnePow • C.gradedTensorInclusion D N M (n+1) i (j+1) a b m (by omega) hab
          (TensorProduct.map LinearMap.id (D.gradedDifferential b j (j+1)) y)))
end CodexAIGC.MixedHodge.WeightedCochainComplex
