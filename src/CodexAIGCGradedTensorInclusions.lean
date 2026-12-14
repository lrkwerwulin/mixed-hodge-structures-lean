import CodexAIGCTensorWeightNaturality
import CodexAIGCFilteredMixedTensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

theorem tensorWeight_inclusion_preserves (n i j : ℤ) (hij : i+j=n) (m : ℤ) :
    (((C.weight i).tensorConvolution (D.weight j)).step m).map
      (ιTensorObj C.complex D.complex i j n hij).hom ≤ (C.tensorWeight D N M n).step m := by
  have hj : j=n-i := by omega
  subst j
  exact le_iSup (fun i : ℤ =>
    (((C.weight i).tensorConvolution (D.weight (n-i))).step m).map
      (CochainTensor.inclusion C.complex D.complex n i).hom) i

def gradedTensorInclusion (n i j a b m : ℤ) (hij : i+j=n) (hab : a+b=m) :
    (C.weight i).Graded a ⊗[K] (D.weight j).Graded b →ₗ[K]
      ((C.tensor D N M).weight n).Graded m :=
  (gradedMap _ _ _ _ (ιTensorObj C.complex D.complex i j n hij).hom
    (fun x hx => C.tensorWeight_inclusion_preserves D N M n i j hij m ⟨x,hx,rfl⟩)
    (fun x hx => C.tensorWeight_inclusion_preserves D N M n i j hij (m-1) ⟨x,hx,rfl⟩)).comp
      (tensorPairGradedMap (C.weight i) (D.weight j) a b m hab)

theorem gradedTensorInclusion_class (n i j a b m : ℤ) (hij : i+j=n) (hab : a+b=m)
    (x : (C.weight i).step a) (y : (D.weight j).step b) :
    C.gradedTensorInclusion D N M n i j a b m hij hab
      (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[K]
        ((D.weight j).gradedDenominator b).mkQ y) =
    gradedClass ((C.tensor D N M).weight n |>.step m)
      ((C.tensor D N M).weight n |>.step (m-1))
      ⟨(ιTensorObj C.complex D.complex i j n hij).hom (x.val ⊗ₜ[K] y.val),
        C.tensorWeight_tmul_mem D N M n i j a b m hij (by omega) x x.property y y.property⟩ := by
  change gradedMap
    (((C.weight i).tensorConvolution (D.weight j)).step m)
    (((C.weight i).tensorConvolution (D.weight j)).step (m-1))
    ((C.tensorWeight D N M n).step m) ((C.tensorWeight D N M n).step (m-1))
    (ιTensorObj C.complex D.complex i j n hij).hom
    (fun x hx => C.tensorWeight_inclusion_preserves D N M n i j hij m ⟨x,hx,rfl⟩)
    (fun x hx => C.tensorWeight_inclusion_preserves D N M n i j hij (m-1) ⟨x,hx,rfl⟩)
    (tensorPairGradedMap (C.weight i) (D.weight j) a b m hab
      (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[K]
        ((D.weight j).gradedDenominator b).mkQ y)) = _
  rw [tensorPairGradedMap_class]
  rfl
end CodexAIGC.MixedHodge.WeightedCochainComplex
