import CodexAIGCKoszulClassMapInterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

open SymmetricExteriorDifferential

/-- The usual homology is the kernel of the outgoing differential on the
quotient by incoming boundaries. The map takes the same cycle representative
before and after taking the quotient. -/
def homologyKernelIso (f : M →ₗ[ℚ] N) (a q : ℕ) :
    (KoszulInteriorHomology.shortComplex f a q).homology ≅
      ModuleCat.of ℚ (outgoingOnQuotient f a q).ker := by
  let S := KoszulInteriorHomology.shortComplex f a q
  let B := (d f (a+1) q).range
  let E := outgoingOnQuotient f a q
  let u : S.g.hom.ker →ₗ[ℚ] E.ker :=
    (B.mkQ.comp S.g.hom.ker.subtype).codRestrict E.ker (fun x => by
      apply LinearMap.mem_ker.mpr
      exact LinearMap.mem_ker.mp x.property)
  have hker : S.moduleCatToCycles.range = u.ker := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change B.mkQ (d f (a+1) q y) = 0
      exact LinearMap.mem_ker.mp (B.ker_mkQ.symm ▸ LinearMap.mem_range_self _ y)
    · intro x hx
      have hx₀ : B.mkQ x.val = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change x.val ∈ B.mkQ.ker at hx₀
      rw [B.ker_mkQ] at hx₀
      obtain ⟨y, hy⟩ := hx₀
      exact ⟨y, Subtype.ext hy⟩
  have hu : Function.Surjective u := by
    intro x
    obtain ⟨z, hz⟩ := B.mkQ_surjective x.val
    have hcycles : d f a (q+1) z = 0 := by
      change E (B.mkQ z) = 0
      rw [hz]
      exact LinearMap.mem_ker.mp x.property
    exact ⟨⟨z, hcycles⟩, Subtype.ext hz⟩
  exact S.moduleCatHomologyIso ≪≫
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (LinearMap.quotKerEquivOfSurjective u hu)).toModuleIso

#print axioms homologyKernelIso

end CodexAIGC.KoszulCohomologyNaturality

