import CodexAIGCKoszulPositivePresheafClass
import CodexAIGCKoszulPresheafOutgoing
import CodexAIGCKoszulSectionClassIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}} {P Q : T.Presheaf (ModuleCat ℚ)}

/-- At the highest degree the canonical class map is an isomorphism
of presheaves with the categorical cokernel of the incoming differential. -/
def topPresheafClassIso (f : P ⟶ Q) (q : ℕ) :
    presheafTerm (kernel f) (cokernel f) 0 (q+1) ≅ cokernel (presheafDifferential f 0 q) := by
  let c := presheafClass f 0 q
  letI : ∀ U, IsIso (c.app U) := by
    intro U
    change IsIso ((sectionTermIso f 0 (q+1) U).hom ≫ (topClassIso (f.app U).hom q).hom ≫
      (sectionCokernelIso (presheafDifferential f 0 q) U).inv)
    infer_instance
  refine NatIso.ofComponents (fun U => asIso (c.app U)) ?_
  intro U V j
  exact c.naturality j

/-- The interior class map factors through the kernel of the outgoing map
on the categorical boundary quotient. -/
theorem presheafClass_cycles (f : P ⟶ Q) (a q : ℕ) :
    presheafClass f (a+1) q ≫ cokernel.desc (presheafShort f a q).f (presheafShort f a q).g
      (presheafShort f a q).zero = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := (sectionTermIso f (a+1) (q+1) U).hom x
  let z := classMap (f.app U).hom (a+1) q y
  let S := presheafShort f a q
  change (cokernel.desc S.f S.g S.zero).app U ((sectionCokernelIso S.f U).inv z) = 0
  rw [presheafOutgoing_value]
  have hz : z ∈ (outgoingOnQuotient (f.app U).hom a q).ker :=
    classMap_interior_image (f.app U).hom a q ▸ LinearMap.mem_range_self _ y
  exact LinearMap.mem_ker.mp hz

def presheafCycleClass (f : P ⟶ Q) (a q : ℕ) :
    presheafTerm (kernel f) (cokernel f) (a+1) (q+1) ⟶
      kernel (cokernel.desc (presheafShort f a q).f (presheafShort f a q).g
        (presheafShort f a q).zero) :=
  kernel.lift _ (presheafClass f (a+1) q) (presheafClass_cycles f a q)

#print axioms topPresheafClassIso
#print axioms presheafClass_cycles
#print axioms presheafCycleClass

end CodexAIGC.KoszulCohomologyNaturality

