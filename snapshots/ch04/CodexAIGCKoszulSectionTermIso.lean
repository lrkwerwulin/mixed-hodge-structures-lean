import CodexAIGCKoszulSectionKernels
import CodexAIGCKoszulBoundaryClassMap
import CodexAIGCKoszulPresheafClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}} {P Q : T.Presheaf (ModuleCat ℚ)}

theorem restrictionSquare (f : P ⟶ Q) {U V : (Opens T)ᵒᵖ} (j : U ⟶ V) :
    (Q.map j).hom.comp (f.app U).hom = (f.app V).hom.comp (P.map j).hom :=
  (congrArg ModuleCat.Hom.hom (f.naturality j)).symm

def sectionTermIso (f : P ⟶ Q) (a q : ℕ) (U : (Opens T)ᵒᵖ) :
    (presheafTerm (kernel f) (cokernel f) a q).obj U ≅
      ModuleCat.of ℚ (Term (f.app U).hom.ker (Q.obj U ⧸ (f.app U).hom.range) a q) :=
  tensorIso ((SymmetricPowerStalk.power a).mapIso (sectionKernelIso f U))
    ((ExteriorPowerStalk.power q).mapIso (sectionCokernelIso f U))

theorem sectionTermIso_pure (f : P ⟶ Q) (a q : ℕ) (U : (Opens T)ᵒᵖ)
    (v : Fin a → (kernel f).obj U) (w : Fin q → (cokernel f).obj U) :
    (sectionTermIso f a q U).hom
      (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w) =
      SymmetricPower.tprod ℚ (fun i => (sectionKernelIso f U).hom (v i)) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ q (fun i => (sectionCokernelIso f U).hom (w i)) := by
  change (((SymmetricPowerStalk.power a).map (sectionKernelIso f U).hom) ⊗ₘ
    ((ExteriorPowerStalk.power q).map (sectionCokernelIso f U).hom))
      (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w) = _
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  exact congrArg₂ (fun s t => s ⊗ₜ[ℚ] t)
    (SymmetricPowerMap.map_tprod (sectionKernelIso f U).hom.hom v)
    (exteriorPower.map_apply_ιMulti (sectionCokernelIso f U).hom.hom w)

set_option maxHeartbeats 450000 in
/-- The tensor of the concrete section kernel and quotient carries exactly the
restriction of the corresponding categorical presheaf tensor. -/
theorem sectionTermIso_restrict (f : P ⟶ Q) (a q : ℕ) {U V : (Opens T)ᵒᵖ}
    (j : U ⟶ V) :
    (presheafTerm (kernel f) (cokernel f) a (q+1)).map j ≫ (sectionTermIso f a (q+1) V).hom =
      (sectionTermIso f a (q+1) U).hom ≫ ModuleCat.ofHom
        (sourceMap (f.app U).hom (f.app V).hom (P.map j).hom (Q.map j).hom
          (restrictionSquare f j) a q) := by
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro v w
  let r : (kernel f).obj U →ₗ[ℚ] (kernel f).obj V := ((kernel f).map j).hom
  let s : (cokernel f).obj U →ₗ[ℚ] (cokernel f).obj V := ((cokernel f).map j).hom
  have ht : (TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) r) (exteriorPower.map (q+1) s))
      (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w) =
      SymmetricPower.tprod ℚ (fun i => r (v i)) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ (q+1) (fun i => s (w i)) := by
    rw [TensorProduct.map_tmul, SymmetricPowerMap.map_tprod, exteriorPower.map_apply_ιMulti]
    rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, presheafTerm_map]
  change (sectionTermIso f a (q+1) V).hom
    ((TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) r) (exteriorPower.map (q+1) s))
      (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w)) = _
  rw [ht]
  change (sectionTermIso f a (q+1) V).hom
        (SymmetricPower.tprod ℚ (fun i => (kernel f).map j (v i)) ⊗ₜ[ℚ]
          exteriorPower.ιMulti ℚ (q+1) (fun i => (cokernel f).map j (w i))) =
    sourceMap (f.app U).hom (f.app V).hom (P.map j).hom (Q.map j).hom
      (restrictionSquare f j) a q ((sectionTermIso f a (q+1) U).hom
        (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w))
  rw [sectionTermIso_pure, sectionTermIso_pure]
  choose z hz using fun i => (f.app U).hom.range.mkQ_surjective ((sectionCokernelIso f U).hom (w i))
  have hw (i : Fin (q+1)) : w i = (sectionCokernelIso f U).inv ((f.app U).hom.range.mkQ (z i)) := by
    rw [hz i]
    simp only [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  have hv (i : Fin a) :
      (sectionKernelIso f V).hom ((kernel f).map j (v i)) =
        kernelMap (f.app U).hom (f.app V).hom (P.map j).hom (Q.map j).hom
          (restrictionSquare f j) ((sectionKernelIso f U).hom (v i)) :=
    Subtype.ext (sectionKernel_restrict f j (v i))
  have he : (fun i => (sectionCokernelIso f V).hom ((cokernel f).map j (w i))) =
      fun i => (f.app V).hom.range.mkQ (Q.map j (z i)) := by
    funext i
    rw [hw i, sectionCokernel_restrict]
  rw [funext hv, he, ← funext hz]
  simp only [sourceMap, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
    exteriorPower.map_apply_ιMulti]
  rfl

#print axioms sectionTermIso
#print axioms sectionTermIso_restrict

end CodexAIGC.KoszulCohomologyNaturality

