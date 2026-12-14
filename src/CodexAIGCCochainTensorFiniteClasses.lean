import CodexAIGCCochainTensorFiniteSum
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
open scoped DirectSum TensorProduct
variable {K : Type u} [Field K] (C D : CochainComplex (ModuleCat.{u} K) ℤ)
variable (N M n : ℤ) [C.IsStrictlyGE N] [D.IsStrictlyGE M]
/-- The finite-degree tensor equivalence is the actual sum of canonical tensor inclusions. -/
theorem finiteTermEquiv_lof (i : FiniteDegreeIndex N M n)
    (x : C.X i.val ⊗[K] D.X (n-i.val)) :
    finiteTermEquiv C D N M n
      (DirectSum.lof K (FiniteDegreeIndex N M n)
        (fun i => C.X i.val ⊗[K] D.X (n-i.val)) i x) =
      (inclusion C D n i.val).hom x := by
  exact DirectSum.toModule_lof K
    (M := fun i : FiniteDegreeIndex N M n => C.X i.val ⊗[K] D.X (n-i.val)) i x

theorem finiteTermEquiv_comp_lof (i : FiniteDegreeIndex N M n) :
    (finiteTermEquiv C D N M n).toLinearMap.comp
      (DirectSum.lof K (FiniteDegreeIndex N M n)
        (fun i => C.X i.val ⊗[K] D.X (n-i.val)) i) =
      (inclusion C D n i.val).hom := by
  apply LinearMap.ext
  intro x
  exact finiteTermEquiv_lof C D N M n i x
end CodexAIGC.MixedHodge.CochainTensor