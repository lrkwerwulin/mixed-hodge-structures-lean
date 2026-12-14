import CodexAIGCExteriorFieldContractionCofactor

/-! Prepared genuine contraction criterion for primitive wedge generators.
No Lefschetz or primitive compatibility is assumed. -/
noncomputable section
namespace CodexAIGC.MixedHodge.FieldExteriorContraction
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem contraction_ιMulti_zero_of_annihilates (f : Module.Dual K M) (k : ℕ)
    (v : Fin k → M) (hf : ∀i,f (v i)=0) :
    contraction f (ExteriorAlgebra.ιMulti K k v)=0 := by
  cases k with
  | zero => simp [contraction,ExteriorAlgebra.ιMulti_zero_apply]
  | succ k =>
    rw [contraction_ιMulti_cofactor]
    apply Finset.sum_eq_zero
    intro i _
    simp only [hf i,mul_zero,zero_smul]

theorem pair_contraction_ιMulti_zero (f g : Module.Dual K M) (k : ℕ)
    (v : Fin k → M) (h : (∀i,f (v i)=0) ∨ (∀i,g (v i)=0)) :
    contraction g (contraction f (ExteriorAlgebra.ιMulti K k v))=0 := by
  rcases h with hf|hg
  · rw [contraction_ιMulti_zero_of_annihilates f k v hf,map_zero]
  · cases k with
    | zero => simp [contraction,ExteriorAlgebra.ιMulti_zero_apply]
    | succ k =>
      rw [contraction_ιMulti_cofactor,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul]
      have hgi : ∀j,g (i.removeNth v j)=0 := fun j => hg (i.succAbove j)
      rw [contraction_ιMulti_zero_of_annihilates g k (i.removeNth v) hgi,smul_zero]

end CodexAIGC.MixedHodge.FieldExteriorContraction
