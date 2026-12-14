import CodexAIGCCochainTensorFinite
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
open scoped DirectSum TensorProduct
variable {K : Type u} [Field K] (C D : CochainComplex (ModuleCat.{u} K) ℤ)
variable (N M n : ℤ) [C.IsStrictlyGE N] [D.IsStrictlyGE M]
abbrev FiniteDegreeIndex := ↥(Finset.Icc N (n-M))
def finiteTermMap : (⨁ i : FiniteDegreeIndex N M n, C.X i.val ⊗[K] D.X (n-i.val)) →ₗ[K]
    (complex C D).X n :=
  DirectSum.toModule K (FiniteDegreeIndex N M n) _ (fun i => (inclusion C D n i.val).hom)
def finiteTermCoordinates : (complex C D).X n →ₗ[K]
    ∀ i : FiniteDegreeIndex N M n, C.X i.val ⊗[K] D.X (n-i.val) :=
  LinearMap.pi (fun i => (DirectSum.component K (DegreeIndex n) _ ⟨(i.val,n-i.val),by omega⟩).comp
    (coordinates C D n).toLinearMap)
omit [C.IsStrictlyGE N] [D.IsStrictlyGE M] in
theorem finiteTermCoordinates_comp :
    (finiteTermCoordinates C D N M n).comp (finiteTermMap C D N M n) =
    (DirectSum.linearEquivFunOnFintype K (FiniteDegreeIndex N M n)
      (fun i => C.X i.val ⊗[K] D.X (n-i.val))).toLinearMap := by
  classical
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro t
  funext i
  change (coordinates C D n ((finiteTermMap C D N M n)
    (DirectSum.lof K (FiniteDegreeIndex N M n) (fun i => C.X i.val ⊗[K] D.X (n-i.val)) j t))) ⟨(i.val,n-i.val),by omega⟩ =
    (DirectSum.lof K (FiniteDegreeIndex N M n) (fun i => C.X i.val ⊗[K] D.X (n-i.val)) j t) i
  rw [show finiteTermMap C D N M n (DirectSum.lof K (FiniteDegreeIndex N M n) (fun i => C.X i.val ⊗[K] D.X (n-i.val)) j t) =
    (inclusion C D n j.val).hom t from DirectSum.toModule_lof K (M := fun i : FiniteDegreeIndex N M n => C.X i.val ⊗[K] D.X (n-i.val)) j t]
  rw [coordinates_inclusion C D n (⟨(j.val,n-j.val),by omega⟩ : DegreeIndex n) t]
  by_cases hi : i=j
  · subst j
    simp
  · have hh : (⟨(i.val,n-i.val),by omega⟩ : DegreeIndex n) ≠ ⟨(j.val,n-j.val),by omega⟩ := by
      intro he
      apply hi
      apply Subtype.ext
      exact congrArg (fun z : DegreeIndex n => z.val.1) he
    simp only [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ hh,DirectSum.of_eq_of_ne _ _ _ hi]
omit [C.IsStrictlyGE N] [D.IsStrictlyGE M] in
theorem finiteTermMap_injective : Function.Injective (finiteTermMap C D N M n) := by
  intro x y hxy
  apply (DirectSum.linearEquivFunOnFintype K (FiniteDegreeIndex N M n)
    (fun i => C.X i.val ⊗[K] D.X (n-i.val))).injective
  have hh := congrArg (finiteTermCoordinates C D N M n) hxy
  simpa only [← LinearMap.comp_apply,finiteTermCoordinates_comp,LinearEquiv.coe_coe] using hh
theorem finiteTermMap_surjective : Function.Surjective (finiteTermMap C D N M n) := by
  classical
  have ht : (⨆ i : ℤ, LinearMap.range (inclusion C D n i).hom) ≤ LinearMap.range (finiteTermMap C D N M n) := by
    refine iSup_le fun i => ?_
    rintro x ⟨y,rfl⟩
    by_cases hi : i∈Finset.Icc N (n-M)
    · refine ⟨DirectSum.of (fun i : FiniteDegreeIndex N M n => C.X i.val ⊗[K] D.X (n-i.val)) ⟨i,hi⟩ y,?_⟩
      exact DirectSum.toModule_lof K (M := fun i : FiniteDegreeIndex N M n => C.X i.val ⊗[K] D.X (n-i.val)) ⟨i,hi⟩ y
    · rw [inclusion_zero_outside C D N M n i hi]
      exact ⟨0,by simp⟩
  rw [summands_span] at ht
  exact LinearMap.range_eq_top.mp (top_unique ht)
def finiteTermEquiv : (⨁ i : FiniteDegreeIndex N M n, C.X i.val ⊗[K] D.X (n-i.val)) ≃ₗ[K]
    (complex C D).X n :=
  LinearEquiv.ofBijective (finiteTermMap C D N M n)
    ⟨finiteTermMap_injective C D N M n,finiteTermMap_surjective C D N M n⟩
end CodexAIGC.MixedHodge.CochainTensor
