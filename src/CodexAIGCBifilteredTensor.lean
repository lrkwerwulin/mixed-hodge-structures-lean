import CodexAIGCFilteredMixedTensor
import CodexAIGCBifilteredComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex
namespace BifilteredCochainComplex
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)

/-- The actual total tensor W filtration is the sum of the summand Hodge convolutions. -/
def tensorFiltration (N M n : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    DecreasingFiltration K ((CochainTensor.complex C.complex D.complex).X n) :=
  DecreasingFiltration.finiteFamilySum
    (fun i : ℤ => (C.filtration i).tensorConvolution (D.filtration (n-i)))
    (fun i : ℤ => (CochainTensor.inclusion C.complex D.complex n i).hom)
    (Finset.Icc N (n-M)) (fun i hi => CochainTensor.inclusion_zero_outside C.complex D.complex N M n i hi)
    (CochainTensor.summands_span C.complex D.complex n)

@[simp] theorem tensorFiltration_step (N M n p : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    (C.tensorFiltration D N M n).step p =
      ⨆ i : ℤ, (((C.filtration i).tensorConvolution (D.filtration (n-i))).step p).map
        (CochainTensor.inclusion C.complex D.complex n i).hom := by
  simp [tensorFiltration]

/-- An actual filtered tensor generator belongs to the convolution total step. -/
theorem tensorFiltration_tmul_mem (N M n i j a b m : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    (hij : i+j=n) (hab : m≤a+b) (x : C.complex.X i) (hx : x∈(C.filtration i).step a)
    (y : D.complex.X j) (hy : y∈(D.filtration j).step b) :
    (HomologicalComplex.ιTensorObj C.complex D.complex i j n hij).hom (x ⊗ₜ[K] y) ∈
      (C.tensorFiltration D N M n).step m := by
  dsimp only [tensorFiltration]
  rw [decreasing_finiteFamilySum_step]
  have hj : j=n-i := by omega
  subst j
  apply (le_iSup (fun i : ℤ =>
    (((C.filtration i).tensorConvolution (D.filtration (n-i))).step m).map
      (CochainTensor.inclusion C.complex D.complex n i).hom) i)
  refine ⟨x ⊗ₜ[K] y,?_,rfl⟩
  apply (le_iSup (fun a : ℤ => tensorSubspace ((C.filtration i).step a) ((D.filtration (n-i)).step (m-a))) a)
  refine ⟨(⟨x,hx⟩ : (C.filtration i).step a) ⊗ₜ[K]
    (⟨y,(D.filtration (n-i)).antitone (by omega) hy⟩ : (D.filtration (n-i)).step (m-a)),?_⟩
  simp [TensorProduct.mapIncl]

/-- The actual Koszul differential preserves the total decreasing convolution. -/
theorem tensorFiltration_preserves_succ (N M n m : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    ((C.tensorFiltration D N M n).step m).map
      ((CochainTensor.complex C.complex D.complex).d n (n+1)).hom ≤
      (C.tensorFiltration D N M (n+1)).step m := by
  dsimp only [tensorFiltration]
  simp only [decreasing_finiteFamilySum_step]
  change (⨆ i : ℤ, (⨆ a : ℤ, tensorSubspace ((C.filtration i).step a)
    ((D.filtration (n-i)).step (m-a))).map (CochainTensor.inclusion C.complex D.complex n i).hom).map _ ≤ _
  rw [← tensorFiltration_step C D N M (n+1) m]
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
    · exact C.tensorFiltration_tmul_mem D N M (n+1) (i+1) (n-i) a (m-a) m (by omega) (by omega)
        ((C.complex.d i (i+1)).hom x)
        (C.filtration_preserves i (i+1) a ⟨x,x.property,rfl⟩) y y.property
    · have hy := C.tensorFiltration_tmul_mem D N M (n+1) i (n-i+1) a (m-a) m (by omega) (by omega)
        x x.property ((D.complex.d (n-i) (n-i+1)).hom y)
        (D.filtration_preserves (n-i) (n-i+1) (m-a) ⟨y,y.property,rfl⟩)
      simpa [Units.smul_def] using
        ((C.tensorFiltration D N M (n+1)).step m).toAddSubgroup.zsmul_mem hy (i.negOnePow : ℤ)
  | add x y hx hy =>
    simpa only [map_add] using Submodule.add_mem ((C.tensorFiltration D N M (n+1)).step m) hx hy

/-- Actual same-coefficient bifiltered total tensor, without assuming any purity. -/
def tensor (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    BifilteredCochainComplex.{u} K where
  toWeightedCochainComplex := C.toWeightedCochainComplex.tensor D.toWeightedCochainComplex N M
  filtration := fun n => C.tensorFiltration D N M n
  filtration_preserves := by
    intro i j p
    by_cases hij : j=i+1
    · subst j
      exact C.tensorFiltration_preserves_succ D N M i p
    · change ((C.tensorFiltration D N M i).step p).map
        ((CochainTensor.complex C.complex D.complex).d i j).hom ≤ _
      rw [(CochainTensor.complex C.complex D.complex).shape i j (by change ¬i+1=j; omega),
        ModuleCat.hom_zero,Submodule.map_zero]
      exact bot_le
end BifilteredCochainComplex
end CodexAIGC.MixedHodge



