import CodexAIGCKoszulSectionKernels
import CodexAIGCKoszulPresheafClass
import CodexAIGCKoszulClassMapInterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}} {P Q : T.Presheaf (ModuleCat ℚ)}

def presheafShort (f : P ⟶ Q) (a q : ℕ) : ShortComplex (T.Presheaf (ModuleCat ℚ)) :=
  ShortComplex.mk (presheafDifferential f (a+1) q) (presheafDifferential f a (q+1))
    (presheafDifferential_sq f a q)

/-- The outgoing map on the presheaf cokernel evaluates to the linear
differential on the boundary quotient. -/
theorem presheafOutgoing_value (f : P ⟶ Q) (a q : ℕ) (U : (Opens T)ᵒᵖ)
    (z : BoundaryQuotient (f.app U).hom (a+1) q) :
    (cokernel.desc (presheafShort f a q).f (presheafShort f a q).g
      (presheafShort f a q).zero).app U ((sectionCokernelIso (presheafShort f a q).f U).inv z) =
      outgoingOnQuotient (f.app U).hom a q z := by
  let S := presheafShort f a q
  let B := (SymmetricExteriorDifferential.d (f.app U).hom (a+1) q).range
  let e := sectionCokernelIso S.f U
  obtain ⟨v, rfl⟩ := B.mkQ_surjective z
  have he : e.inv (B.mkQ v) = (cokernel.π S.f).app U v := by
    have h := congrArg (fun x => e.inv x) (sectionCokernel_value S.f U v)
    change e.inv (e.hom ((cokernel.π S.f).app U v)) = e.inv (B.mkQ v) at h
    simpa only [← ConcreteCategory.comp_apply, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] using h.symm
  change (cokernel.desc S.f S.g S.zero).app U (e.inv (B.mkQ v)) = S.g.app U v
  rw [he]
  have h := congrArg (fun t => t.app U) (cokernel.π_desc S.f S.g S.zero)
  exact ConcreteCategory.congr_hom h v

/-- The usual presheaf homology is the kernel of the same outgoing map. -/
def presheafHomologyKernelIso (f : P ⟶ Q) (a q : ℕ) :
    (presheafShort f a q).homology ≅
      kernel (cokernel.desc (presheafShort f a q).f (presheafShort f a q).g
        (presheafShort f a q).zero) :=
  (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (presheafShort f a q)).homologyIso

#print axioms presheafOutgoing_value
#print axioms presheafHomologyKernelIso

end CodexAIGC.KoszulCohomologyNaturality

