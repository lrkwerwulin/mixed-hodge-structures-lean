import CodexAIGCCochainDirectSum
import CodexAIGCActualTensorScalarFunctor
import CodexAIGCBifilteredComplex
import CodexAIGCDirectSumSubspaces
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-! Arbitrary rational direct sums commute with actual complexification.
No finite-index, finite-term, strictness or Hodge-purity assumptions.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory Complexification
open scoped TensorProduct DirectSum
variable {I : Type} [DecidableEq I]

instance actualTensorFunctor_additive :
    (NativeScalarExtension.actualTensorFunctor (R:=ℚ) (S:=ℂ)).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    exact LinearMap.baseChange_add (A:=ℂ) f.hom g.hom

def scalarComplex (C : CochainComplex (ModuleCat ℚ) ℤ) :
    CochainComplex (ModuleCat ℂ) ℤ :=
  ((NativeScalarExtension.actualTensorFunctor (R:=ℚ) (S:=ℂ)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj C

def scalarTermEquiv (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ) :
    Carrier ((complex C).X n) ≃ₗ[ℂ] (complex (fun i => scalarComplex (C i))).X n :=
  TensorProduct.directSumRight ℚ ℂ ℂ (fun i => (C i).X n)

@[simp] theorem scalarTermEquiv_tmul_lof
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ) (i : I) (z : ℂ) (x : (C i).X n) :
    scalarTermEquiv C n (z ⊗ₜ[ℚ] DirectSum.lof ℚ I (fun i => (C i).X n) i x) =
    DirectSum.lof ℂ I (fun i => Carrier ((C i).X n)) i (z ⊗ₜ[ℚ] x) :=
  TensorProduct.directSumRight_tmul_lof (R:=ℚ) (S:=ℂ)
    (M₁':=ℂ) (M₂:=fun i => (C i).X n) z i x

theorem scalarTermEquiv_inclusion
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ) (i : I) :
    (scalarTermEquiv C n).toLinearMap.comp
      ((DirectSum.lof ℚ I (fun i => (C i).X n) i).baseChange ℂ) =
    DirectSum.lof ℂ I (fun i => Carrier ((C i).X n)) i := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
    change scalarTermEquiv C n (z ⊗ₜ[ℚ] DirectSum.lof ℚ I (fun i => (C i).X n) i x) = _
    exact scalarTermEquiv_tmul_lof C n i z x
  | add x y hx hy => simp only [map_add,hx,hy]

theorem scalarTermEquiv_d
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n m : ℤ) :
    (scalarTermEquiv C m).toLinearMap.comp (((complex C).d n m).hom.baseChange ℂ) =
    ((complex (fun i => scalarComplex (C i))).d n m).hom.comp (scalarTermEquiv C n).toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | of i x =>
      change scalarTermEquiv C m
        (z ⊗ₜ[ℚ] (DirectSum.lmap (fun i => ((C i).d n m).hom)
          (DirectSum.lof ℚ I (fun i => (C i).X n) i x))) =
        (DirectSum.lmap (fun i => ((C i).d n m).hom.baseChange ℂ))
          (scalarTermEquiv C n (z ⊗ₜ[ℚ] DirectSum.lof ℚ I (fun i => (C i).X n) i x))
      rw [DirectSum.lmap_lof,scalarTermEquiv_tmul_lof,scalarTermEquiv_tmul_lof,DirectSum.lmap_lof]
      rfl
  | add x y hx hy => simp only [map_add,hx,hy]

def scalarComplexIso (C : I → CochainComplex (ModuleCat ℚ) ℤ) :
    scalarComplex (complex C) ≅ complex (fun i => scalarComplex (C i)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (scalarTermEquiv C n).toModuleIso)
    (by
      intro n m hnm
      apply ModuleCat.hom_ext
      exact (scalarTermEquiv_d C n m).symm)

/-- The same whole-chain comparison starting from mathlib's native dictionary,
through the proved actual scalar-extension natural isomorphism. -/
def nativeScalarComplexIso (C : I → CochainComplex (ModuleCat ℚ) ℤ) :
    ((ModuleCat.extendScalars (algebraMap ℚ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (complex C) ≅ complex (fun i => scalarComplex (C i)) :=
  (CategoryTheory.NatIso.mapHomologicalComplex
    (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ))
    (ComplexShape.up ℤ)).app (complex C) ≪≫ scalarComplexIso C

@[simp] theorem scalarComplex_filtered_eq (C : FilteredRationalCochainComplex.{0}) :
    scalarComplex C.complex = C.complexifiedComplex := rfl

/-- Native scalar extension of the actual rational DS cochain complex
identifies with the DS of the actual frozen complexified complexes. -/
def filteredFamilyScalarComplexIso (C : I → FilteredRationalCochainComplex.{0}) :
    ((ModuleCat.extendScalars (algebraMap ℚ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (complex (fun i => (C i).complex)) ≅
      complex (fun i => (C i).complexifiedComplex) :=
  nativeScalarComplexIso (fun i => (C i).complex)

/-- Exact coordinate-subspace equality, so arbitrary induced F subspaces
are transported without a filtration-compatibility assumption. -/
theorem scalarTermEquiv_subspace
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ)
    (S : ∀ i, Submodule ℂ (Carrier ((C i).X n))) :
    (⨆ i, (S i).map ((DirectSum.lof ℚ I (fun i => (C i).X n) i).baseChange ℂ)).map
      (scalarTermEquiv C n).toLinearMap = directSumSubspace S := by
  rw [Submodule.map_iSup,directSumSubspace_eq_iSup]
  congr 1
  funext i
  rw [← Submodule.map_comp,scalarTermEquiv_inclusion]
end CodexAIGC.MixedHodge.CochainDirectSum