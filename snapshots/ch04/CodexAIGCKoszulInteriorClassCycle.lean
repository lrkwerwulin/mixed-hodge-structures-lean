import CodexAIGCHomologyCycleClassNormalization
import CodexAIGCKoszulSectionClassIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

attribute [local implicit_reducible] CodexAIGC.KoszulInteriorHomology.shortComplex

namespace CodexAIGC.KoszulInteriorClassCycle

open KoszulCohomologyNaturality SymmetricExteriorDifferential
open HomologyCycleClassNormalization

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

/-- The pure representatives used by the canonical class map are actual
cycles when their symmetric factors are in the exponential kernel. -/
def pureCycle (f : M →ₗ[ℚ] N) (a q : ℕ) (v : Fin (a+1) → f.ker)
    (w : Fin (q+1) → N) : (d f a (q+1)).ker := by
  refine ⟨SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ (q+1) w, ?_⟩
  apply LinearMap.mem_ker.mpr
  rw [d_pure]
  apply Finset.sum_eq_zero
  intro i hi
  rw [LinearMap.mem_ker.mp (v i).property]
  have hz : exteriorPower.ιMulti ℚ (q+1+1) (Fin.cons (0 : N) w) = 0 :=
    (exteriorPower.ιMulti ℚ (q+1+1)).map_coord_zero 0 rfl
  rw [hz, TensorProduct.tmul_zero]

/-- The older concrete homology-kernel isomorphism preserves the actual
incoming-boundary class of each cycle. -/
theorem kernelIso_cycle_value (f : M →ₗ[ℚ] N) (a q : ℕ) (z : (d f a (q+1)).ker) :
    ((homologyKernelIso f a q).hom
      (cycleClass (KoszulInteriorHomology.shortComplex f a q) z)).val =
        (d f (a+1) q).range.mkQ z.val := by
  simp only [homologyKernelIso, Iso.trans_hom, ConcreteCategory.comp_apply,
    cycleClass_quotient] <;> rfl

/-- The homomorphism of the existing canonical interior class isomorphism
is the actual homology class of the original pure cycle representative. -/
theorem interiorClassIso_pure (f : M →ₗ[ℚ] N) (a q : ℕ)
    (v : Fin (a+1) → f.ker) (w : Fin (q+1) → N) :
    (interiorClassIso f a q).hom
        (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
          exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i))) =
      cycleClass (KoszulInteriorHomology.shortComplex f a q) (pureCycle f a q v w) := by
  let e := homologyKernelIso f a q
  let z := SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i))
  have hclass : e.hom ((interiorClassIso f a q).hom z) = interiorCycleMap f a q z := by
    change e.hom (e.inv (interiorCycleMap f a q z)) = _
    exact ConcreteCategory.congr_hom e.inv_hom_id _
  apply ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1
  apply Subtype.ext
  exact (congrArg Subtype.val hclass).trans
    ((classMap_generator f (a+1) q v w).trans
      (kernelIso_cycle_value f a q (pureCycle f a q v w)).symm)

end CodexAIGC.KoszulInteriorClassCycle

#print axioms CodexAIGC.KoszulInteriorClassCycle.pureCycle
#print axioms CodexAIGC.KoszulInteriorClassCycle.kernelIso_cycle_value
#print axioms CodexAIGC.KoszulInteriorClassCycle.interiorClassIso_pure
