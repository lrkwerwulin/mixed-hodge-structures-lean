import Mathlib.Algebra.DirectSum.Module
noncomputable section
namespace CodexAIGC.MixedHodge
open scoped DirectSum
variable {K I J : Type*} [Field K] [DecidableEq I] [DecidableEq J]
 {V : I → J → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module K (V i j)]

def sigmaPairSwap : (Σ _ : I, J) ≃ (Σ _ : J, I) where
  toFun ij := ⟨ij.2,ij.1⟩
  invFun ji := ⟨ji.2,ji.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def directSumSwap : (⨁ i, ⨁ j, V i j) ≃ₗ[K] ⨁ j, ⨁ i, V i j :=
  (DirectSum.sigmaLcurryEquiv K (δ := V)).symm.trans
    ((DirectSum.lequivCongrLeft K (sigmaPairSwap (I := I) (J := J))).trans
      (DirectSum.sigmaLcurryEquiv K (δ := fun j i => V i j)))
theorem directSumSwap_apply (x : ⨁ i, ⨁ j, V i j) (j : J) (i : I) :
    directSumSwap (K := K) x j i = x i j := rfl
theorem directSumSwap_lof (i : I) (j : J) (x : V i j) :
    directSumSwap (K := K)
      (DirectSum.lof K I (fun i => ⨁ j, V i j) i (DirectSum.lof K J (V i) j x)) =
      DirectSum.lof K J (fun j => ⨁ i, V i j) j
        (DirectSum.lof K I (fun i => V i j) i x) := by
  apply DFinsupp.ext
  intro j'
  apply DFinsupp.ext
  intro i'
  rw [directSumSwap_apply]
  by_cases hi : i=i'
  · subst i'
    by_cases hj : j=j'
    · subst j'
      simp
    · simp [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)]
  · by_cases hj : j=j'
    · subst j'
      simp [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)]
    · simp [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)]
end CodexAIGC.MixedHodge
