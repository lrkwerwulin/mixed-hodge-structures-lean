import CodexAIGCCochainTensorSummands
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.Algebra.Category.ModuleCat.Products
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K]
abbrev DegreeIndex (n : ℤ) := {ij : ℤ×ℤ // ij.1+ij.2=n}

/-- The actual tensor-total term identifies with its algebraic direct sum. -/
def coordinates (C D : CochainComplex (ModuleCat.{u} K) ℤ) (n : ℤ) :
    (complex C D).X n ≃ₗ[K]
      ⨁ ij : DegreeIndex n, (C.X ij.val.1) ⊗[K] (D.X ij.val.2) :=
  (ModuleCat.coprodIsoDirectSum
    (fun ij : DegreeIndex n => ModuleCat.of K ((C.X ij.val.1) ⊗[K] (D.X ij.val.2)))).toLinearEquiv

@[simp] theorem coordinates_inclusion (C D : CochainComplex (ModuleCat.{u} K) ℤ)
    (n : ℤ) (ij : DegreeIndex n) (x : (C.X ij.val.1) ⊗[K] (D.X ij.val.2)) :
    coordinates C D n ((HomologicalComplex.ιTensorObj C D ij.val.1 ij.val.2 n ij.property).hom x)=
      DirectSum.lof K (DegreeIndex n) (fun ij => (C.X ij.val.1) ⊗[K] (D.X ij.val.2)) ij x := by
  exact congrArg (fun f => f.hom x)
    (ModuleCat.ι_coprodIsoDirectSum_hom
      (fun ij : DegreeIndex n => ModuleCat.of K ((C.X ij.val.1) ⊗[K] (D.X ij.val.2))) ij)
end CodexAIGC.MixedHodge.CochainTensor

