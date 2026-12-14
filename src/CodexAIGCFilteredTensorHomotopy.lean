import CodexAIGCBifilteredTensorMaps
import CodexAIGCFilteredHomotopyComponents
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
namespace CochainTensor
open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K]
  {C C' D D' : CochainComplex (ModuleCat.{u} K) ℤ}

theorem tensorHomotopyLeft_inclusion {f f' : C ⟶ C'} (h : Homotopy f f') (g : D ⟶ D')
    (i j n : ℤ) (hij : i+j=n) (x : C.X i ⊗[K] D.X j) :
    ((tensorHomotopyLeft h g).hom n (n-1)).hom ((ιTensorObj C D i j n hij).hom x)=
      (ιTensorObj C' D' (i-1) j (n-1) (by omega)).hom
        (TensorProduct.map (h.hom i (i-1)).hom (g.f j).hom x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hh := congrArg (fun t => t.hom (x ⊗ₜ[K] y))
      (HomologicalComplex.mapBifunctorMapHomotopy.ιMapBifunctor_hom₁ h g
        (MonoidalCategory.curriedTensor (ModuleCat.{u} K)) (ComplexShape.up ℤ)
        (i-1) i j n (n-1) hij (by simp))
    rw [HomologicalComplex.ιMapBifunctorOrZero_eq C' D'
      (MonoidalCategory.curriedTensor (ModuleCat.{u} K)) (ComplexShape.up ℤ)
      (i-1) j (n-1) (by change (i-1)+j=n-1; omega)] at hh
    simpa [tensorHomotopyLeft,ComplexShape.ε₁,one_smul,ModuleCat.hom_comp,LinearMap.comp_apply,
      ModuleCat.hom_whiskerLeft,ModuleCat.hom_whiskerRight,TensorProduct.map_tmul,
      LinearMap.lTensor_tmul,LinearMap.rTensor_tmul] using! hh
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy

theorem tensorHomotopyRight_inclusion (f : C ⟶ C') {g g' : D ⟶ D'} (h : Homotopy g g')
    (i j n : ℤ) (hij : i+j=n) (x : C.X i ⊗[K] D.X j) :
    ((tensorHomotopyRight f h).hom n (n-1)).hom ((ιTensorObj C D i j n hij).hom x)=
      i.negOnePow • (ιTensorObj C' D' i (j-1) (n-1) (by omega)).hom
        (TensorProduct.map (f.f i).hom (h.hom j (j-1)).hom x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hh := congrArg (fun t => t.hom (x ⊗ₜ[K] y))
      (HomologicalComplex.mapBifunctorMapHomotopy.ιMapBifunctor_hom₂ f h
        (MonoidalCategory.curriedTensor (ModuleCat.{u} K)) (ComplexShape.up ℤ)
        i (j-1) j n (n-1) hij (by simp))
    rw [HomologicalComplex.ιMapBifunctorOrZero_eq C' D'
      (MonoidalCategory.curriedTensor (ModuleCat.{u} K)) (ComplexShape.up ℤ)
      i (j-1) (n-1) (by change i+(j-1)=n-1; omega)] at hh
    simpa [tensorHomotopyRight,ComplexShape.ε₂,ModuleCat.hom_comp,LinearMap.comp_apply,
      ModuleCat.hom_whiskerLeft,ModuleCat.hom_whiskerRight,TensorProduct.map_tmul,
      LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,Linear.units_smul_comp,
      ModuleCat.hom_smul,LinearMap.smul_apply] using! hh
  | add x y hx hy => simpa only [map_add,smul_add] using congrArg₂ (·+·) hx hy
end CochainTensor
namespace BifilteredCochainComplex
variable {K : Type u} [Field K]
open CategoryTheory HomologicalComplex
open scoped TensorProduct

theorem tensorFiltration_inclusion_le (C D : BifilteredCochainComplex.{u} K)
    (N M n i j p : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] (hij : i+j=n) :
    (((C.filtration i).tensorConvolution (D.filtration j)).step p).map
      (ιTensorObj C.complex D.complex i j n hij).hom ≤ (C.tensorFiltration D N M n).step p := by
  have hj : j=n-i := by omega
  subst j
  rw [C.tensorFiltration_step D N M n p]
  exact le_iSup (fun i : ℤ => (((C.filtration i).tensorConvolution
    (D.filtration (n-i))).step p).map (CochainTensor.inclusion C.complex D.complex n i).hom) i

variable {C C' D D' : BifilteredCochainComplex.{u} K}

theorem tensorHomotopyLeft_preserves {f f' : C.complex ⟶ C'.complex} (h : Homotopy f f')
    (g : D.complex ⟶ D'.complex)
    (hh : ∀ i j p, ((C.filtration i).step p).map (h.hom i j).hom ≤ (C'.filtration j).step p)
    (hg : ∀ j p, ((D.filtration j).step p).map (g.f j).hom ≤ (D'.filtration j).step p)
    (N M N' M' n p : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    [C'.complex.IsStrictlyGE N'] [D'.complex.IsStrictlyGE M'] :
    ((C.tensorFiltration D N M n).step p).map
      ((CochainTensor.tensorHomotopyLeft h g).hom n (n-1)).hom ≤
        (C'.tensorFiltration D' N' M' (n-1)).step p := by
  rw [C.tensorFiltration_step D N M n p,Submodule.map_iSup]
  apply iSup_le
  intro i y hy
  obtain ⟨z,⟨x,hx,rfl⟩,rfl⟩ := hy
  rw [CochainTensor.tensorHomotopyLeft_inclusion h g i (n-i) n (by omega) x]
  apply tensorFiltration_inclusion_le C' D' N' M' (n-1) (i-1) (n-i) p (by omega)
  refine ⟨_,?_,rfl⟩
  exact decreasing_tensorConvolution_preserves _ _ _ _ (h.hom i (i-1)).hom (g.f (n-i)).hom
    (hh i (i-1)) (hg (n-i)) p ⟨x,hx,rfl⟩

theorem tensorHomotopyRight_preserves (f : C.complex ⟶ C'.complex)
    {g g' : D.complex ⟶ D'.complex} (h : Homotopy g g')
    (hf : ∀ i p, ((C.filtration i).step p).map (f.f i).hom ≤ (C'.filtration i).step p)
    (hh : ∀ i j p, ((D.filtration i).step p).map (h.hom i j).hom ≤ (D'.filtration j).step p)
    (N M N' M' n p : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    [C'.complex.IsStrictlyGE N'] [D'.complex.IsStrictlyGE M'] :
    ((C.tensorFiltration D N M n).step p).map
      ((CochainTensor.tensorHomotopyRight f h).hom n (n-1)).hom ≤
        (C'.tensorFiltration D' N' M' (n-1)).step p := by
  rw [C.tensorFiltration_step D N M n p,Submodule.map_iSup]
  apply iSup_le
  intro i y hy
  obtain ⟨z,⟨x,hx,rfl⟩,rfl⟩ := hy
  rw [CochainTensor.tensorHomotopyRight_inclusion f h i (n-i) n (by omega) x]
  have hv : (ιTensorObj C'.complex D'.complex i (n-i-1) (n-1) (by omega)).hom
      (TensorProduct.map (f.f i).hom (h.hom (n-i) (n-i-1)).hom x) ∈
        (C'.tensorFiltration D' N' M' (n-1)).step p := by
    apply tensorFiltration_inclusion_le C' D' N' M' (n-1) i (n-i-1) p (by omega)
    refine ⟨_,?_,rfl⟩
    exact decreasing_tensorConvolution_preserves _ _ _ _ (f.f i).hom (h.hom (n-i) (n-i-1)).hom
      (hf i) (hh (n-i) (n-i-1)) p ⟨x,hx,rfl⟩
  simpa only [Units.smul_def,Submodule.mem_toAddSubgroup] using!
    ((C'.tensorFiltration D' N' M' (n-1)).step p).toAddSubgroup.zsmul_mem hv (i.negOnePow : ℤ)
end BifilteredCochainComplex
end CodexAIGC.MixedHodge

