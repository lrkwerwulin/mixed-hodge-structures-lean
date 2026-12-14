import CodexAIGCBifilteredTensor
import CodexAIGCCochainTensorHomotopy
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K]
  {C C' D D' : CochainComplex (ModuleCat.{u} K) ℤ}

theorem tensorHom_inclusion (f : C ⟶ C') (g : D ⟶ D') (i j n : ℤ) (hij : i+j=n)
    (x : C.X i ⊗[K] D.X j) :
    ((HomologicalComplex.tensorHom f g).f n).hom ((ιTensorObj C D i j n hij).hom x)=
      (ιTensorObj C' D' i j n hij).hom (TensorProduct.map (f.f i).hom (g.f j).hom x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hh := congrArg (fun t => t.hom (x ⊗ₜ[K] y))
      (HomologicalComplex.ι_mapBifunctorMap f g
        (MonoidalCategory.curriedTensor (ModuleCat.{u} K)) (ComplexShape.up ℤ) i j n hij)
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,
      ModuleCat.hom_whiskerLeft,ModuleCat.hom_whiskerRight,TensorProduct.map_tmul,
      LinearMap.lTensor_tmul,LinearMap.rTensor_tmul] using! hh
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
end CochainTensor
namespace BifilteredCochainComplex
variable {K : Type u} [Field K]
  {C C' D D' : BifilteredCochainComplex.{u} K}

theorem tensorHom_preserves (f : C.complex ⟶ C'.complex) (g : D.complex ⟶ D'.complex)
    (hf : ∀ i p, ((C.filtration i).step p).map (f.f i).hom ≤ (C'.filtration i).step p)
    (hg : ∀ j p, ((D.filtration j).step p).map (g.f j).hom ≤ (D'.filtration j).step p)
    (N M N' M' n p : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    [C'.complex.IsStrictlyGE N'] [D'.complex.IsStrictlyGE M'] :
    ((C.tensorFiltration D N M n).step p).map ((HomologicalComplex.tensorHom f g).f n).hom ≤
      (C'.tensorFiltration D' N' M' n).step p := by
  rw [C.tensorFiltration_step D N M n p,Submodule.map_iSup,
    C'.tensorFiltration_step D' N' M' n p]
  apply iSup_le
  intro i y hy
  obtain ⟨z,⟨x,hx,rfl⟩,rfl⟩ := hy
  rw [CochainTensor.tensorHom_inclusion f g i (n-i) n (by omega) x]
  apply le_iSup (fun i : ℤ => (((C'.filtration i).tensorConvolution
    (D'.filtration (n-i))).step p).map (CochainTensor.inclusion C'.complex D'.complex n i).hom) i
  refine ⟨_,?_,rfl⟩
  exact decreasing_tensorConvolution_preserves _ _ _ _ (f.f i).hom (g.f (n-i)).hom
    (hf i) (hg (n-i)) p ⟨x,hx,rfl⟩
end BifilteredCochainComplex
end CodexAIGC.MixedHodge


