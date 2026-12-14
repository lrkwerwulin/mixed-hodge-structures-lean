import CodexAIGCCochainTensorIsomorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K] {C D C' D' : BifilteredCochainComplex.{u} K}

theorem component_inv_hodge (e : C.complex ≅ C'.complex)
    (he : ∀ i p, ((C.filtration i).step p).map (e.hom.f i).hom = (C'.filtration i).step p)
    (i p : ℤ) :
    ((C'.filtration i).step p).map (e.inv.f i).hom = (C.filtration i).step p := by
  rw [← he i p,← Submodule.map_comp]
  have hid : (e.inv.f i).hom.comp (e.hom.f i).hom = LinearMap.id := by
    exact congrArg ModuleCat.Hom.hom (congrArg (fun f => f.f i) e.hom_inv_id)
  rw [hid,Submodule.map_id]

theorem tensorComplexIso_hodge (e : C.complex ≅ C'.complex) (f : D.complex ≅ D'.complex)
    (he : ∀ i p, ((C.filtration i).step p).map (e.hom.f i).hom = (C'.filtration i).step p)
    (hf : ∀ i p, ((D.filtration i).step p).map (f.hom.f i).hom = (D'.filtration i).step p)
    (N M N' M' n p : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    [C'.complex.IsStrictlyGE N'] [D'.complex.IsStrictlyGE M'] :
    ((C.tensorFiltration D N M n).step p).map
      (((CochainTensor.complexIso e f).hom.f n).hom) = (C'.tensorFiltration D' N' M' n).step p := by
  have hforward := tensorHom_preserves e.hom f.hom
    (fun i p => (he i p).le) (fun i p => (hf i p).le) N M N' M' n p
  have hback := tensorHom_preserves e.inv f.inv
    (fun i p => (component_inv_hodge e he i p).le)
    (fun i p => (component_inv_hodge f hf i p).le) N' M' N M n p
  rw [← CochainTensor.complexIso_hom] at hforward
  rw [← CochainTensor.complexIso_inv] at hback
  apply le_antisymm hforward
  intro y hy
  let E := (Hom.isoApp (CochainTensor.complexIso e f) n).toLinearEquiv
  refine ⟨E.symm y,?_,E.apply_symm_apply y⟩
  exact hback ⟨y,hy,rfl⟩
end CodexAIGC.MixedHodge.BifilteredCochainComplex