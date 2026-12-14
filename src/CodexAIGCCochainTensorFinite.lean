import CodexAIGCCochainTensorKunneth
import Mathlib.RingTheory.Finiteness.Finsupp
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory Limits HomologicalComplex
open scoped DirectSum TensorProduct
variable {K : Type u} [Field K]

theorem tensorTerm_finite (C D : CochainComplex (ModuleCat.{u} K) ℤ) (N M n : ℤ)
    [C.IsStrictlyGE N] [D.IsStrictlyGE M]
    (hC : ∀ i, FiniteDimensional K (C.X i)) (hD : ∀ j, FiniteDimensional K (D.X j)) :
    FiniteDimensional K ((complex C D).X n) := by
  classical
  let S := Finset.Icc N (n-M)
  let A (i : S) := C.X i.val ⊗[K] D.X (n-i.val)
  let t : (⨁ i : S, A i) →ₗ[K] (complex C D).X n :=
    DirectSum.toModule K S _ (fun i => (inclusion C D n i.val).hom)
  haveI (i : S) : FiniteDimensional K (A i) := by
    letI := hC i.val
    letI := hD (n-i.val)
    exact inferInstance
  letI : FiniteDimensional K (⨁ i : S, A i) :=
    FiniteDimensional.of_injective (DFinsupp.linearEquivFunOnFintype (R := K) (M := A)).toLinearMap
      (DFinsupp.linearEquivFunOnFintype (R := K) (M := A)).injective
  have ht : (⨆ i : ℤ, LinearMap.range (inclusion C D n i).hom) ≤ LinearMap.range t := by
    apply iSup_le
    intro i x hx
    obtain ⟨y,rfl⟩ := hx
    by_cases hi : i ∈ S
    · refine ⟨DirectSum.of (fun i : S => A i) ⟨i,hi⟩ y,?_⟩
      exact DirectSum.toModule_lof (M := fun i : S => A i) K ⟨i,hi⟩ y
    · rw [inclusion_zero_outside C D N M n i hi]
      exact ⟨0,by simp⟩
  rw [summands_span] at ht
  exact FiniteDimensional.of_surjective t (LinearMap.range_eq_top.mp (top_unique ht))

theorem cohomologyZero_boundedBelow (C : BifilteredCochainComplex.{u} K) (N : ℤ)
    [C.complex.IsStrictlyGE N] : C.cohomologyZeroComplex.IsStrictlyGE N := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  change IsZero (C.complex.homology i)
  exact (C.complex.sc i).isZero_homology_of_isZero_X₂
      (C.complex.isZero_of_isStrictlyGE N i hi)

theorem tensorCohomology_finite (C D : BifilteredCochainComplex.{u} K)
    (hC : C.DifferentialStrict) (hD : D.DifferentialStrict) (N M n : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    (hCF : ∀ i, FiniteDimensional K (C.complex.homology i))
    (hDF : ∀ j, FiniteDimensional K (D.complex.homology j)) :
    FiniteDimensional K ((complex C.complex D.complex).homology n) := by
  letI := cohomologyZero_boundedBelow C N
  letI := cohomologyZero_boundedBelow D M
  letI := tensorTerm_finite C.cohomologyZeroComplex D.cohomologyZeroComplex N M n hCF hDF
  let e := ((cohomologyTensorHomotopyEquiv C D hC hD).toHomologyIso n).toLinearEquiv.trans
    (zeroDifferentialHomologyIso (complex C.cohomologyZeroComplex D.cohomologyZeroComplex)
      (tensor_d_eq_zero _ _ (fun _ _ => rfl) (fun _ _ => rfl)) n).toLinearEquiv
  exact FiniteDimensional.of_injective e.toLinearMap e.injective
end CodexAIGC.MixedHodge.CochainTensor


