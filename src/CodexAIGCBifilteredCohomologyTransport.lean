import CodexAIGCBifilteredHomologyMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
variable {K : Type v} [Field K] {C D : BifilteredCochainComplex.{u} K}

def homologyIsoLinearEquiv (e : C.complex ≅ D.complex) (n : ℤ) :
    C.complex.homology n ≃ₗ[K] D.complex.homology n :=
  ((homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).mapIso e).toLinearEquiv

theorem homologyIsoLinearEquiv_filtration (e : C.complex ≅ D.complex)
    (he : ∀ n p, ((C.filtration n).step p).map (e.hom.f n).hom = (D.filtration n).step p)
    (n p : ℤ) :
    ((C.cohomologyFiltration n).step p).map
      (homologyIsoLinearEquiv e n).toLinearMap = (D.cohomologyFiltration n).step p := by
  have hi : ∀ n p, ((D.filtration n).step p).map (e.inv.f n).hom ≤ (C.filtration n).step p := by
    intro n p
    rw [← he n p,← Submodule.map_comp]
    have hid : (e.inv.f n).hom.comp (e.hom.f n).hom = LinearMap.id := by
      exact congrArg ModuleCat.Hom.hom (congrArg (fun f => f.f n) e.hom_inv_id)
    rw [hid,Submodule.map_id]
  have hforward := actualHomologyMap_preserves (C := C) (D := D) e.hom
    (fun n p => (he n p).le) n p
  have hback := actualHomologyMap_preserves (C := D) (D := C) e.inv hi n p
  apply le_antisymm hforward
  intro y hy
  let E := homologyIsoLinearEquiv e n
  refine ⟨E.symm y,?_,E.apply_symm_apply y⟩
  exact hback ⟨y,hy,rfl⟩
end CodexAIGC.MixedHodge.BifilteredCochainComplex
