import CodexAIGCGradedTensorDifferentials
import CodexAIGCCochainTensorCoordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

def gradedTensorMapTerm (a b m n : ℤ) (hab : a+b=m) :
    (CochainTensor.complex (C.weightGraded a) (D.weightGraded b)).X n →ₗ[K]
      ((C.tensor D N M).weightGraded m).X n :=
  (DirectSum.toModule K (CochainTensor.DegreeIndex n) _
    (fun ij => C.gradedTensorInclusion D N M n ij.val.1 ij.val.2 a b m ij.property hab)).comp
      (CochainTensor.coordinates (C.weightGraded a) (D.weightGraded b) n).toLinearMap

theorem gradedTensorMapTerm_inclusion (a b m n i j : ℤ) (hab : a+b=m) (hij : i+j=n)
    (t : (C.weight i).Graded a ⊗[K] (D.weight j).Graded b) :
    C.gradedTensorMapTerm D N M a b m n hab
      ((ιTensorObj (C.weightGraded a) (D.weightGraded b) i j n hij).hom t) =
    C.gradedTensorInclusion D N M n i j a b m hij hab t := by
  change (DirectSum.toModule K (CochainTensor.DegreeIndex n) _
    (fun ij => C.gradedTensorInclusion D N M n ij.val.1 ij.val.2 a b m ij.property hab))
      (CochainTensor.coordinates (C.weightGraded a) (D.weightGraded b) n
        ((ιTensorObj (C.weightGraded a) (D.weightGraded b) i j n hij).hom t)) = _
  rw [CochainTensor.coordinates_inclusion _ _ n ⟨(i,j),hij⟩]
  change (DirectSum.toModule K (CochainTensor.DegreeIndex n) _
    (fun ij => C.gradedTensorInclusion D N M n ij.val.1 ij.val.2 a b m ij.property hab))
    (DirectSum.lof K (CochainTensor.DegreeIndex n)
      (fun ij => (C.weight ij.val.1).Graded a ⊗[K] (D.weight ij.val.2).Graded b)
      ⟨(i,j),hij⟩ t) = _
  rw [DirectSum.toModule_lof]

def gradedTensorMap (a b m : ℤ) (hab : a+b=m) :
    CochainTensor.complex (C.weightGraded a) (D.weightGraded b) ⟶
      (C.tensor D N M).weightGraded m where
  f n := ModuleCat.ofHom (C.gradedTensorMapTerm D N M a b m n hab)
  comm' n n' hnn' := by
    have hn' : n'=n+1 := hnn'.symm
    subst n'
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    symm
    change C.gradedTensorMapTerm D N M a b m (n+1) hab
      (((CochainTensor.complex (C.weightGraded a) (D.weightGraded b)).d n (n+1)).hom
        ((ιTensorObj (C.weightGraded a) (D.weightGraded b) i j n hij).hom (x ⊗ₜ[K] y))) =
      (C.tensor D N M).gradedDifferential m n (n+1)
        (C.gradedTensorMapTerm D N M a b m n hab
          ((ιTensorObj (C.weightGraded a) (D.weightGraded b) i j n hij).hom (x ⊗ₜ[K] y)))
    rw [CochainTensor.inclusion_d_tmul]
    simp only [Units.smul_def]
    rw [map_add,map_zsmul,
      gradedTensorMapTerm_inclusion,gradedTensorMapTerm_inclusion,gradedTensorMapTerm_inclusion]
    simpa only [TensorProduct.map_tmul,LinearMap.id_apply,Units.smul_def] using!
      (C.gradedTensorInclusion_d D N M n i j a b m hij hab (x ⊗ₜ[K] y)).symm
end CodexAIGC.MixedHodge.WeightedCochainComplex
