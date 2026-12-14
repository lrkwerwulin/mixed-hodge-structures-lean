import CodexAIGCKoszulClassMapInjective
import CodexAIGCKoszulClassMapTop
import CodexAIGCKoszulHomologyKernelIso
import CodexAIGCKoszulBottomClassIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- The normalized linear map to the cycles of the quotient. Its composite
with the kernel inclusion is the natural map of boundary classes. -/
def interiorCycleMap (f : M →ₗ[ℚ] N) (a q : ℕ) :
    Term f.ker (N ⧸ f.range) (a+1) (q+1) →ₗ[ℚ] (outgoingOnQuotient f a q).ker :=
  (classMap f (a+1) q).codRestrict _ (fun z =>
    classMap_interior_image f a q ▸ LinearMap.mem_range_self _ z)

def interiorClassIso (f : M →ₗ[ℚ] N) (a q : ℕ) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) (a+1) (q+1)) ≅
      (KoszulInteriorHomology.shortComplex f a q).homology := by
  have h : Function.Bijective (interiorCycleMap f a q) := by
    constructor
    · intro x y hxy
      exact classMap_injective f (a+1) q (congrArg Subtype.val hxy)
    · intro z
      have hz : z.val ∈ (classMap f (a+1) q).range :=
        (classMap_interior_image f a q).symm ▸ z.property
      obtain ⟨x, hx⟩ := hz
      exact ⟨x, Subtype.ext hx⟩
  exact (LinearEquiv.ofBijective (interiorCycleMap f a q) h).toModuleIso ≪≫
    (homologyKernelIso f a q).symm

def topClassIso (f : M →ₗ[ℚ] N) (q : ℕ) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) 0 (q+1)) ≅
      ModuleCat.of ℚ (BoundaryQuotient f 0 q) :=
  (LinearEquiv.ofBijective (classMap f 0 q)
    ⟨classMap_injective f 0 q, classMap_top_surjective f q⟩).toModuleIso

def bottomClassIso (f : M →ₗ[ℚ] N) (a : ℕ) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) (a+1) 0) ≅
      ModuleCat.of ℚ (SymmetricExteriorDifferential.d f a 0).ker :=
  (LinearEquiv.ofBijective (bottomCycleMap f a) (bottomCycleMap_bijective f a)).toModuleIso

#print axioms interiorClassIso
#print axioms topClassIso
#print axioms bottomClassIso

end CodexAIGC.KoszulCohomologyNaturality

