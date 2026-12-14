import CodexAIGCKoszulCohomologyNaturality
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Topology.Sheaves.Abelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}} {P Q : T.Presheaf (ModuleCat ℚ)}

private abbrev eval (U : (Opens T)ᵒᵖ) :=
  (CategoryTheory.evaluation (Opens T)ᵒᵖ (ModuleCat ℚ)).obj U

/-- Evaluation takes the presheaf kernel to the concrete section kernel. -/
def sectionKernelIso (f : P ⟶ Q) (U : (Opens T)ᵒᵖ) :
    (kernel f).obj U ≅ ModuleCat.of ℚ (f.app U).hom.ker :=
  PreservesKernel.iso (eval U) f ≪≫ ModuleCat.kernelIsoKer (f.app U)

/-- Evaluation takes the presheaf cokernel to the concrete section quotient. -/
def sectionCokernelIso (f : P ⟶ Q) (U : (Opens T)ᵒᵖ) :
    (cokernel f).obj U ≅ ModuleCat.of ℚ (Q.obj U ⧸ (f.app U).hom.range) :=
  PreservesCokernel.iso (eval U) f ≪≫ ModuleCat.cokernelIsoRangeQuotient (f.app U)

theorem sectionKernel_value (f : P ⟶ Q) (U : (Opens T)ᵒᵖ) (x : (kernel f).obj U) :
    ((sectionKernelIso f U).hom x).val = (kernel.ι f).app U x := by
  let E := eval U
  let e := PreservesKernel.iso E f
  have h := congrArg (fun v => e.hom ≫ v) (PreservesKernel.iso_inv_ι E f)
  change e.hom ≫ (e.inv ≫ E.map (kernel.ι f)) = e.hom ≫ kernel.ι (E.map f) at h
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h
  have hι : e.hom ≫ kernel.ι (f.app U) = (kernel.ι f).app U := h.symm
  have hh : (sectionKernelIso f U).hom ≫ ModuleCat.ofHom (f.app U).hom.ker.subtype =
      (kernel.ι f).app U := by
    change (e.hom ≫ (ModuleCat.kernelIsoKer (f.app U)).hom) ≫ _ = _
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, hι]
  exact ConcreteCategory.congr_hom hh x

theorem sectionCokernel_value (f : P ⟶ Q) (U : (Opens T)ᵒᵖ) (x : Q.obj U) :
    (sectionCokernelIso f U).hom ((cokernel.π f).app U x) = (f.app U).hom.range.mkQ x := by
  let E := eval U
  have hh : (cokernel.π f).app U ≫ (sectionCokernelIso f U).hom =
      ModuleCat.ofHom (f.app U).hom.range.mkQ := by
    change E.map (cokernel.π f) ≫
      ((PreservesCokernel.iso E f).hom ≫ (ModuleCat.cokernelIsoRangeQuotient (f.app U)).hom) = _
    rw [← Category.assoc, PreservesCokernel.π_iso_hom E f]
    exact ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f.app U)
  exact ConcreteCategory.congr_hom hh x

theorem sectionKernel_restrict (f : P ⟶ Q) {U V : (Opens T)ᵒᵖ} (j : U ⟶ V)
    (x : (kernel f).obj U) :
    ((sectionKernelIso f V).hom ((kernel f).map j x)).val =
      P.map j ((sectionKernelIso f U).hom x).val := by
  rw [sectionKernel_value, sectionKernel_value]
  exact ConcreteCategory.congr_hom ((kernel.ι f).naturality j) x

theorem sectionCokernel_restrict (f : P ⟶ Q) {U V : (Opens T)ᵒᵖ} (j : U ⟶ V)
    (x : Q.obj U) :
    (sectionCokernelIso f V).hom
      ((cokernel f).map j ((sectionCokernelIso f U).inv ((f.app U).hom.range.mkQ x))) =
      (f.app V).hom.range.mkQ (Q.map j x) := by
  have hx := congrArg (fun z => (sectionCokernelIso f U).inv z) (sectionCokernel_value f U x)
  have hπ : (sectionCokernelIso f U).inv ((f.app U).hom.range.mkQ x) =
      (cokernel.π f).app U x := by
    simpa only [← ConcreteCategory.comp_apply, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] using hx.symm
  have h : (cokernel f).map j ((cokernel.π f).app U x) =
      (cokernel.π f).app V (Q.map j x) :=
    (ConcreteCategory.congr_hom ((cokernel.π f).naturality j) x).symm
  rw [hπ, h, sectionCokernel_value]

#print axioms sectionKernelIso
#print axioms sectionCokernelIso
#print axioms sectionKernel_restrict
#print axioms sectionCokernel_restrict

end CodexAIGC.KoszulCohomologyNaturality

