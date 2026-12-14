import CodexAIGCKoszulPresheafTermUnit
import CodexAIGCKoszulSectionTermIso
import CodexAIGCKoszulSectionClassIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}} {P Q : T.Presheaf (ModuleCat ℚ)}

abbrev bottomPresheafMap (f : P ⟶ Q) (a : ℕ) :=
  presheafTermMap (kernel.ι f) (0 : cokernel f ⟶ Q) (a+1) 0

set_option maxHeartbeats 500000 in
theorem bottomPresheafMap_value (f : P ⟶ Q) (a : ℕ) (U : (Opens T)ᵒᵖ) :
    (bottomPresheafMap f a).app U =
      (sectionTermIso f (a+1) 0 U).hom ≫ ModuleCat.ofHom (bottomTermMap (f.app U).hom a) := by
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro v w
  change (bottomPresheafMap f a).app U
        (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 0 w) =
    bottomTermMap (f.app U).hom a ((sectionTermIso f (a+1) 0 U).hom
        (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 0 w))
  rw [sectionTermIso_pure, bottomTermMap_pure]
  unfold bottomPresheafMap
  rw [presheafTermMap_pure]
  have hv : (fun i => (kernel.ι f).app U (v i)) =
      fun i => ((sectionKernelIso f U).hom (v i)).val := by
    funext i
    exact (sectionKernel_value f U (v i)).symm
  rw [hv]
  congr 2
  exact Subsingleton.elim _ _

set_option maxHeartbeats 450000 in
theorem bottomPresheafMap_cycles (f : P ⟶ Q) (a : ℕ) :
    bottomPresheafMap f a ≫ presheafDifferential f a 0 = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (presheafDifferential f a 0).app U ((bottomPresheafMap f a).app U x) = 0
  rw [bottomPresheafMap_value]
  exact LinearMap.congr_fun (bottomTermMap_cycles (f.app U).hom a)
    ((sectionTermIso f (a+1) 0 U).hom x)

set_option maxHeartbeats 600000 in
/-- The zero-degree presheaf cohomology in positive symmetric degree is the
tensor of the symmetric power of the kernel with exterior degree zero. -/
def bottomPresheafClassIso (f : P ⟶ Q) (a : ℕ) :
    presheafTerm (kernel f) (cokernel f) (a+1) 0 ≅ kernel (presheafDifferential f a 0) := by
  let d := presheafDifferential f a 0
  let c := kernel.lift d (bottomPresheafMap f a) (bottomPresheafMap_cycles f a)
  have hc (U : (Opens T)ᵒᵖ) :
      c.app U ≫ (sectionKernelIso d U).hom =
        (sectionTermIso f (a+1) 0 U).hom ≫ (bottomClassIso (f.app U).hom a).hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((sectionKernelIso d U).hom (c.app U x)).val =
      bottomTermMap (f.app U).hom a ((sectionTermIso f (a+1) 0 U).hom x)
    rw [sectionKernel_value, ← ConcreteCategory.comp_apply]
    have h := congrArg (fun u : presheafTerm (kernel f) (cokernel f) (a+1) 0 ⟶
      presheafTerm P Q (a+1) 0 => u.app U) (kernel.lift_ι d (bottomPresheafMap f a)
        (bottomPresheafMap_cycles f a))
    change c.app U ≫ (kernel.ι d).app U = (bottomPresheafMap f a).app U at h
    rw [h, bottomPresheafMap_value]
    rfl
  have hi (U : (Opens T)ᵒᵖ) : IsIso (c.app U) := by
    haveI : IsIso (c.app U ≫ (sectionKernelIso d U).hom) := by rw [hc]; infer_instance
    exact IsIso.of_isIso_comp_right (c.app U) (sectionKernelIso d U).hom
  letI := hi
  refine NatIso.ofComponents (fun U => asIso (c.app U)) ?_
  intro U V j
  exact c.naturality j

private theorem zeroMap_pure (P Q P' Q' : T.Presheaf (ModuleCat ℚ)) (U : (Opens T)ᵒᵖ)
    (v : Fin 0 → P.obj U) (w : Fin 0 → Q.obj U)
    (v' : Fin 0 → P'.obj U) (w' : Fin 0 → Q'.obj U) :
    (presheafTermMap (0 : P ⟶ P') (0 : Q ⟶ Q') 0 0).app U
        (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 0 w) =
      SymmetricPower.tprod ℚ v' ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 0 w' := by
  refine (presheafTermMap_pure (0 : P ⟶ P') (0 : Q ⟶ Q') 0 0 U v w).trans ?_
  exact congrArg₂ (fun s t => s ⊗ₜ[ℚ] t)
    (congrArg (SymmetricPower.tprod ℚ) (Subsingleton.elim _ _))
    (congrArg (exteriorPower.ιMulti ℚ 0) (Subsingleton.elim _ _))

set_option maxHeartbeats 600000 in
private theorem zeroMap_comp (P Q P' Q' : T.Presheaf (ModuleCat ℚ)) :
    presheafTermMap (0 : P ⟶ P') (0 : Q ⟶ Q') 0 0 ≫
      presheafTermMap (0 : P' ⟶ P) (0 : Q' ⟶ Q) 0 0 = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro v w
  let b := presheafTermMap (0 : P' ⟶ P) (0 : Q' ⟶ Q) 0 0
  let v' : Fin 0 → P'.obj U := Fin.elim0
  let w' : Fin 0 → Q'.obj U := Fin.elim0
  exact (congrArg (fun t => b.app U t) (zeroMap_pure P Q P' Q' U v w v' w')).trans
    (zeroMap_pure P' Q' P Q U v' w' v w)

/-- In bidegree (0,0) all restrictions are the canonical restrictions of the
empty tensors, independently of the two input presheaves. -/
def zeroPresheafTermIso (P Q P' Q' : T.Presheaf (ModuleCat ℚ)) :
    presheafTerm P Q 0 0 ≅ presheafTerm P' Q' 0 0 where
  hom := presheafTermMap (0 : P ⟶ P') (0 : Q ⟶ Q') 0 0
  inv := presheafTermMap (0 : P' ⟶ P) (0 : Q' ⟶ Q) 0 0
  hom_inv_id := zeroMap_comp P Q P' Q'
  inv_hom_id := zeroMap_comp P' Q' P Q

#print axioms bottomPresheafClassIso
#print axioms zeroPresheafTermIso

end CodexAIGC.KoszulCohomologyNaturality

