import CodexAIGCCochainTensorDifferential
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex
namespace WeightedCochainComplex
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)

/-- The actual total tensor W filtration is the sum of the summand convolutions. -/
def tensorWeight (N M n : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    IncreasingFiltration K ((CochainTensor.complex C.complex D.complex).X n) :=
  IncreasingFiltration.finiteFamilySum
    (fun i : ℤ => (C.weight i).tensorConvolution (D.weight (n-i)))
    (fun i : ℤ => (CochainTensor.inclusion C.complex D.complex n i).hom)
    (Finset.Icc N (n-M)) (fun i hi => CochainTensor.inclusion_zero_outside C.complex D.complex N M n i hi)
    (CochainTensor.summands_span C.complex D.complex n)

/-- An actual filtered tensor generator belongs to the convolution total step. -/
theorem tensorWeight_tmul_mem (N M n i j a b m : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    (hij : i+j=n) (hab : a+b≤m) (x : C.complex.X i) (hx : x∈(C.weight i).step a)
    (y : D.complex.X j) (hy : y∈(D.weight j).step b) :
    (HomologicalComplex.ιTensorObj C.complex D.complex i j n hij).hom (x ⊗ₜ[K] y) ∈
      (C.tensorWeight D N M n).step m := by
  have hj : j=n-i := by omega
  subst j
  apply (le_iSup (fun i : ℤ =>
    (((C.weight i).tensorConvolution (D.weight (n-i))).step m).map
      (CochainTensor.inclusion C.complex D.complex n i).hom) i)
  refine ⟨x ⊗ₜ[K] y,?_,rfl⟩
  apply (le_iSup (fun a : ℤ => tensorSubspace ((C.weight i).step a) ((D.weight (n-i)).step (m-a))) a)
  refine ⟨(⟨x,hx⟩ : (C.weight i).step a) ⊗ₜ[K]
    (⟨y,(D.weight (n-i)).monotone (by omega) hy⟩ : (D.weight (n-i)).step (m-a)),?_⟩
  simp [TensorProduct.mapIncl]

/-- The actual Koszul differential preserves the total weight convolution. -/
theorem tensorWeight_preserves_succ (N M n m : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    ((C.tensorWeight D N M n).step m).map
      ((CochainTensor.complex C.complex D.complex).d n (n+1)).hom ≤
      (C.tensorWeight D N M (n+1)).step m := by
  change (⨆ i : ℤ, (⨆ a : ℤ, tensorSubspace ((C.weight i).step a)
    ((D.weight (n-i)).step (m-a))).map (CochainTensor.inclusion C.complex D.complex n i).hom).map _ ≤ _
  simp only [Submodule.map_iSup]
  refine iSup_le fun i => iSup_le fun a => ?_
  rintro z ⟨x,⟨v,⟨t,rfl⟩,rfl⟩,rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change ((CochainTensor.complex C.complex D.complex).d n (n+1)).hom
      ((HomologicalComplex.ιTensorObj C.complex D.complex i (n-i) n (by omega)).hom
        (x.val ⊗ₜ[K] y.val)) ∈ _
    rw [CochainTensor.inclusion_d_tmul]
    apply Submodule.add_mem
    · exact C.tensorWeight_tmul_mem D N M (n+1) (i+1) (n-i) a (m-a) m (by omega) (by omega)
        ((C.complex.d i (i+1)).hom x)
        (C.weight_preserves i (i+1) a ⟨x,x.property,rfl⟩) y y.property
    · have hy := C.tensorWeight_tmul_mem D N M (n+1) i (n-i+1) a (m-a) m (by omega) (by omega)
        x x.property ((D.complex.d (n-i) (n-i+1)).hom y)
        (D.weight_preserves (n-i) (n-i+1) (m-a) ⟨y,y.property,rfl⟩)
      simpa [Units.smul_def] using
        ((C.tensorWeight D N M (n+1)).step m).toAddSubgroup.zsmul_mem hy (i.negOnePow : ℤ)
  | add x y hx hy =>
    simpa only [map_add] using Submodule.add_mem ((C.tensorWeight D N M (n+1)).step m) hx hy

/-- A genuine weight-filtered total tensor cochain complex, with derived bounded W. -/
def tensor (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    WeightedCochainComplex.{u} K where
  complex := CochainTensor.complex C.complex D.complex
  weight := fun n => C.tensorWeight D N M n
  weight_preserves := by
    intro i j m
    by_cases hij : j=i+1
    · subst j
      exact C.tensorWeight_preserves_succ D N M i m
    · rw [(CochainTensor.complex C.complex D.complex).shape i j (by change ¬i+1=j; omega),
        ModuleCat.hom_zero,Submodule.map_zero]
      exact bot_le
end WeightedCochainComplex
end CodexAIGC.MixedHodge






