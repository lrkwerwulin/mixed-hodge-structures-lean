import CodexAIGCKoszulPresheafCycleClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}} {P Q : T.Presheaf (ModuleCat ℚ)}

private abbrev outgoing (f : P ⟶ Q) (a q : ℕ) :=
  cokernel.desc (presheafShort f a q).f (presheafShort f a q).g (presheafShort f a q).zero

private theorem cycleClass_value (f : P ⟶ Q) (a q : ℕ) (U : (Opens T)ᵒᵖ)
    (x : (presheafTerm (kernel f) (cokernel f) (a+1) (q+1)).obj U) :
    (sectionCokernelIso (presheafShort f a q).f U).hom
        ((kernel.ι (outgoing f a q)).app U ((presheafCycleClass f a q).app U x)) =
      classMap (f.app U).hom (a+1) q ((sectionTermIso f (a+1) (q+1) U).hom x) := by
  let d := outgoing f a q
  let c := presheafClass f (a+1) q
  let b := sectionCokernelIso (presheafShort f a q).f U
  have h := congrArg (fun u => u.app U) (kernel.lift_ι d c (presheafClass_cycles f a q))
  have hh : (kernel.ι d).app U ((presheafCycleClass f a q).app U x) = c.app U x :=
    ConcreteCategory.congr_hom h x
  rw [hh]
  change b.hom (b.inv (classMap (f.app U).hom (a+1) q
    ((sectionTermIso f (a+1) (q+1) U).hom x))) = _
  simp only [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]

set_option maxHeartbeats 750000 in
/-- The canonical interior classes give an isomorphism of presheaves
with the homology of the corresponding adjacent Koszul maps. -/
def interiorPresheafClassIso (f : P ⟶ Q) (a q : ℕ) :
    presheafTerm (kernel f) (cokernel f) (a+1) (q+1) ≅ (presheafShort f a q).homology := by
  let c := presheafCycleClass f a q
  letI : ∀ U, IsIso (c.app U) := by
    intro U
    let d := outgoing f a q
    let e := sectionTermIso f (a+1) (q+1) U
    let b := sectionCokernelIso (presheafShort f a q).f U
    let k := sectionKernelIso d U
    let j : (kernel d).obj U → BoundaryQuotient (f.app U).hom (a+1) q :=
      fun z => b.hom ((kernel.ι d).app U z)
    have hj : Function.Injective j := by
      intro x y hxy
      apply ((ConcreteCategory.isIso_iff_bijective k.hom).mp inferInstance).1
      apply Subtype.ext
      rw [sectionKernel_value, sectionKernel_value]
      exact ((ConcreteCategory.isIso_iff_bijective b.hom).mp inferInstance).1 hxy
    have hzero (z : (kernel d).obj U) :
        outgoingOnQuotient (f.app U).hom a q (j z) = 0 := by
      have hz : b.inv (j z) = (kernel.ι d).app U z := by
        change b.inv (b.hom ((kernel.ι d).app U z)) = _
        simp only [← ConcreteCategory.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← presheafOutgoing_value f a q U (j z), hz]
      have h := congrArg (fun t => t.app U) (kernel.condition d)
      exact ConcreteCategory.congr_hom h z
    have hc (x : (presheafTerm (kernel f) (cokernel f) (a+1) (q+1)).obj U) :
        j (c.app U x) = classMap (f.app U).hom (a+1) q (e.hom x) :=
      cycleClass_value f a q U x
    apply (ConcreteCategory.isIso_iff_bijective (c.app U)).mpr
    constructor
    · intro x y hxy
      apply ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1
      apply classMap_injective (f.app U).hom (a+1) q
      rw [← hc, hxy, hc]
    · intro z
      have hz : j z ∈ (classMap (f.app U).hom (a+1) q).range := by
        rw [classMap_interior_image]
        exact LinearMap.mem_ker.mpr (hzero z)
      obtain ⟨x, hx⟩ := hz
      refine ⟨e.inv x, hj ?_⟩
      rw [hc]
      change classMap (f.app U).hom (a+1) q ((e.inv ≫ e.hom) x) = j z
      rw [Iso.inv_hom_id, ConcreteCategory.id_apply]
      exact hx
  let ec := NatIso.ofComponents (fun U => asIso (c.app U)) (fun j => c.naturality j)
  exact ec ≪≫ (presheafHomologyKernelIso f a q).symm

#print axioms interiorPresheafClassIso

end CodexAIGC.KoszulCohomologyNaturality

